package mesh.direct;

import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;

/** Small text files the build scripts put next to our classes. */
final class BuildInfo {
    /** The version of this build, for the log. */
    static final String VERSION = read("mesh-version.txt", "dev");

    private BuildInfo() {
    }

    /** The first line of the file, or `otherwise` if this build does not have it. */
    static String read(String name, String otherwise) {
        try (InputStream in = BuildInfo.class.getResourceAsStream("/" + name)) {
            return in == null ? otherwise : new BufferedReader(new InputStreamReader(in, StandardCharsets.UTF_8)).readLine();
        } catch (IOException e) {
            return otherwise;
        }
    }
}
