"""Private prototype. Terminate WSS and rate-limit connections at the edge."""
import asyncio, json, re, secrets
from pathlib import Path
from aiohttp import web

rooms = {}

async def meet(request):
    ws = web.WebSocketResponse(max_msg_size=32768, heartbeat=20)
    await ws.prepare(request)
    sid = secrets.token_hex(12)
    room = ''
    group = None
    try:
        hello = await ws.receive_json(timeout=8)
        if not isinstance(hello,dict): return ws
        room = hello.get('join')
        if not isinstance(room,str) or not re.fullmatch('[a-f0-9]{64}',room): return ws
        if len(rooms)>=128 and room not in rooms: return ws
        group = rooms.setdefault(room,{})
        if len(group)>=8: return ws
        others = list(group)
        group[sid] = ws
        await ws.send_json({'peers':others})
        async for message in ws:
            if message.type != web.WSMsgType.TEXT: break
            data = json.loads(message.data)
            if not isinstance(data,dict) or not isinstance(data.get('to'),str): break
            dest = group.get(data['to'])
            if not dest or dest is ws: continue
            kind = data.get('type')
            if kind not in ('offer','answer') or not isinstance(data.get('sdp'),str): break
            await dest.send_json({'from':sid,'type':kind,'sdp':data['sdp']})
    except (ValueError,TypeError,ConnectionError,asyncio.TimeoutError):
        pass
    finally:
        if group is not None:
            group.pop(sid,None)
            if not group: rooms.pop(room,None)
        await ws.close()
    return ws

async def harness(request):
    js = Path(__file__).resolve().parents[1]/'mobile/android/assets/mesh.js'
    return web.Response(text='<script>'+js.read_text()+'</script>',content_type='text/html')

if __name__ == '__main__':
    app = web.Application()
    app.router.add_get('/meet',meet)
    app.router.add_get('/',harness)
    web.run_app(app,host='127.0.0.1',port=18468,access_log=None)
