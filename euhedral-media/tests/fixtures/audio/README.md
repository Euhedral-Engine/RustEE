# Audio fixtures

Short (0.2 s) streams with a different sine tone in every channel, used by `tests/audio_decoders.rs`.

| Channel | Tone (Hz) |
|---|---|
| mono, front left | 440 |
| front right | 660 |
| front centre | 880 |
| LFE | 110 |
| back left | 1320 |
| back right | 1760 |

The ambisonic stream carries 440, 660, 880 and 1320 Hz in its four channels.

Generated with ffmpeg (native `aac` encoder, `libopus` encoder) from `sine` sources joined with `join` or `amerge`:

- `aac_<layout>_<rate>.aac`: `-c:a aac -f adts`, layouts mono, stereo and 5.1, rates 44100 and 48000.
- `opus_stereo.opus`, `opus_51.opus`: `-c:a libopus -mapping_family 0` (stereo) and `1` (5.1).
- `opus_ambisonic_order1.opus`: `-c:a libopus -mapping_family 2` with four channels.
