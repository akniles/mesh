package chat.mesh.gesh;

import android.content.Context;
import android.webkit.*;
import java.io.*;
import java.util.Scanner;
import org.json.*;

// A local-only WebView supplies WebRTC, never UI or remote code.
final class Internet {
    private final WebView view;
    private final Logbook book;
    private boolean closed;
    interface Update { void show(int count); }

    Internet(Context context, Logbook book, String url, Update update) throws IOException {
        this.book=book;
        String js;
        try (Scanner s=new Scanner(context.getAssets().open("mesh.js"),"UTF-8")) {
            js=s.useDelimiter("\\A").next();
        }
        view=new WebView(context);
        view.getSettings().setJavaScriptEnabled(true);
        view.getSettings().setAllowFileAccess(false);
        view.getSettings().setAllowContentAccess(false);
        view.addJavascriptInterface(new Object(){
            @JavascriptInterface public void count(int n) {
                new android.os.Handler(android.os.Looper.getMainLooper()).post(()->{if(!closed){update.show(n); if(n>0) sync();}});
            }
            @JavascriptInterface public void incoming(String raw) {
                if(raw==null || raw.length()>8192) return;
                new android.os.Handler(android.os.Looper.getMainLooper()).post(()->{
                    if(closed) return;
                    try {
                        JSONObject msg=new JSONObject(raw);
                        String before=book.snapshot();
                        book.insert(msg);
                        if(!book.snapshot().equals(before)) {
                            update.show(-2);
                            send(msg);
                        }
                    } catch(JSONException | IllegalArgumentException ignored) { }
                });
            }
        },"NativeMesh");
        view.setWebViewClient(new WebViewClient(){
            public boolean shouldOverrideUrlLoading(WebView v,WebResourceRequest r){ return true; }
            public void onPageFinished(WebView v,String page){
                if(closed) return;
                v.evaluateJavascript("window.link=mesh("+JSONObject.quote(book.room)+","+JSONObject.quote(url)+
                    ",[{urls:'stun:stun.l.google.com:19302'}],m=>NativeMesh.incoming(JSON.stringify(m)),n=>NativeMesh.count(n));void 0",null);
            }
        });
        view.loadDataWithBaseURL("https://mesh.invalid/","<html><head><meta http-equiv='Content-Security-Policy' content=\"default-src 'none'; script-src 'unsafe-inline'; connect-src wss:\"><script>"+js+"</script></head></html>","text/html","UTF-8",null);
    }
    void sync(){for(JSONObject m:book.all()) send(m);}
    private void send(JSONObject m){
        String encoded=android.util.Base64.encodeToString(m.toString().getBytes(java.nio.charset.StandardCharsets.UTF_8),android.util.Base64.NO_WRAP);
        view.evaluateJavascript("window.link && link.send(JSON.parse(new TextDecoder().decode(Uint8Array.from(atob('"+encoded+"'),c=>c.charCodeAt(0)))))",null);
    }
    void stop(){closed=true;view.destroy();}
}
