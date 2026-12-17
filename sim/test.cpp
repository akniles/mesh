#define SIM_TEST
#include "mesh.cpp"
int main(){
    Phone a,b,c;
    a.online.set(1); b.online.set(7);
    c.online.set(1); c.online.set(7);
    assert(contact(a,b,1,7)==INF);
    int stored=contact(a,c,1,7);
    assert(stored==1 && contact(c,b,stored,7)==7);
    assert(contact(a,c,2,7)==INF);
}
