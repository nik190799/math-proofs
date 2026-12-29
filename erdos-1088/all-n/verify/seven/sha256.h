// SHA-256 of a file as 64 hexadecimal digits ("" if the file cannot be read); used to recognise the lists that the programs read
#pragma once
#include <cstdint>
#include <fstream>
#include <iterator>
#include <string>
inline std::string sha256(const std::string&name){
  std::ifstream f(name,std::ios::binary); if(!f)return ""; std::string s((std::istreambuf_iterator<char>(f)),std::istreambuf_iterator<char>());
  uint32_t K[64],H[8]; int n=0;   // fractional parts of the cube roots and square roots of the first primes, computed in integers
  for(int p=2;n<64;p++){bool pr=true;for(int q=2;q*q<=p;q++)if(p%q==0)pr=false;if(!pr)continue; typedef unsigned __int128 W;
    W r=0;for(int b=36;b>=0;b--){W t=r|((W)1<<b);if(t*t*t<=((W)p<<96))r=t;}K[n]=(uint32_t)r; if(n<8){W q=0;for(int b=36;b>=0;b--){W t=q|((W)1<<b);if(t*t<=((W)p<<64))q=t;}H[n]=(uint32_t)q;} n++;}
  uint64_t bits=8*(uint64_t)s.size(); s+=(char)0x80; while(s.size()%64!=56)s+='\0'; for(int i=7;i>=0;i--)s+=(char)(bits>>(8*i));
  auto R=[](uint32_t x,int k){return x>>k|x<<(32-k);};
  for(size_t o=0;o<s.size();o+=64){uint32_t w[64],v[8]; for(int i=0;i<16;i++){w[i]=0;for(int j=0;j<4;j++)w[i]=w[i]<<8|(unsigned char)s[o+4*i+j];}
    for(int i=16;i<64;i++)w[i]=w[i-16]+(R(w[i-15],7)^R(w[i-15],18)^w[i-15]>>3)+w[i-7]+(R(w[i-2],17)^R(w[i-2],19)^w[i-2]>>10);
    for(int i=0;i<8;i++)v[i]=H[i];
    for(int i=0;i<64;i++){uint32_t a=v[7]+(R(v[4],6)^R(v[4],11)^R(v[4],25))+((v[4]&v[5])^(~v[4]&v[6]))+K[i]+w[i],b=(R(v[0],2)^R(v[0],13)^R(v[0],22))+((v[0]&v[1])^(v[0]&v[2])^(v[1]&v[2]));
      for(int j=7;j;j--){v[j]=v[j-1];} v[4]+=a; v[0]=a+b;}
    for(int i=0;i<8;i++)H[i]+=v[i];}
  std::string r;for(uint32_t h:H)for(int i=28;i>=0;i-=4)r+="0123456789abcdef"[h>>i&15]; return r;}
