# Everything build.sh needs besides the files in tools.txt. Google's Android tools exist only for x86-64.
FROM --platform=linux/amd64 eclipse-temurin:17-jdk
RUN apt-get update -qq \
 && apt-get install -y -qq --no-install-recommends nsis python3 unzip curl ca-certificates openssl \
 && rm -rf /var/lib/apt/lists/*
