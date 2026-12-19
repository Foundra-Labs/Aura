import Foundra.AuraFiveSequence
import Foundra.AuraEnforceModel

/-! A 3–1 result with three false reports. The ninth report arrives
    1,000 slots after review. Reconstruct the pre-finalization ABI and
    prove the guarded release calls credit the exact intended balances. -/
set_option warningAsError true
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraFive.Witness
open AuraObserveMarket hiding entrypoint
open AuraProvenanceIndependence
open Delivery (input record wallet balance field)

private def value (off : UInt64) : UInt64 :=
  if off < 1128 then
    if off < 480 then
      if off < 240 then
        if off < 112 then
          if off < 56 then
            if off < 24 then
              if off < 8 then
                if off == 0 then 0x0000000000000002 else 0
              else
                if off < 16 then
                  if off == 8 then 0x00000000000100ff else 0
                else
                  if off == 16 then 0x06127f78928100cd else 0
            else
              if off < 40 then
                if off < 32 then
                  if off == 24 then 0xc1e9fd001a57961c else 0
                else
                  if off == 32 then 0x0c1a72f4f98fa1bc else 0
              else
                if off < 48 then
                  if off == 40 then 0x8b40d6470d73c658 else 0
                else
                  if off == 48 then 0x7991ec669cd14547 else 0
          else
            if off < 80 then
              if off < 64 then
                if off == 56 then 0xf19e4056700925fa else 0
              else
                if off < 72 then
                  if off == 64 then 0x8ffd4ba7a1b66769 else 0
                else
                  if off == 72 then 0x150663598f52fd7a else 0
            else
              if off < 96 then
                if off < 88 then
                  if off == 80 then 0x00000000007fa580 else 0
                else
                  if off == 88 then 0x00000000000004a0 else 0
              else
                if off < 104 then
                  if off == 96 then 0x0000000000000001 else 0
                else
                  if off == 104 then 0x0000000000000005 else 0
        else
          if off < 176 then
            if off < 136 then
              if off < 120 then
                if off == 112 then 0x000000000000000a else 0
              else
                if off < 128 then
                  if off == 120 then 0x0000000000000014 else 0
                else
                  if off == 128 then 0x000000000001d4c0 else 0
            else
              if off < 160 then
                if off < 152 then
                  if off == 136 then 0x00000000000445c0 else 0
                else
                  if off == 152 then 0x2679ba838e4542ba else 0
              else
                if off < 168 then
                  if off == 160 then 0xafcab99a3e8f8bba else 0
                else
                  if off == 168 then 0x51c5a8dd18491c0f else 0
          else
            if off < 208 then
              if off < 192 then
                if off < 184 then
                  if off == 176 then 0x4bb76510eb7a4f08 else 0
                else
                  if off == 184 then 0x3ce63fbd677b747f else 0
              else
                if off < 200 then
                  if off == 192 then 0x5601e4df3967732a else 0
                else
                  if off == 200 then 0x680fe746733422d6 else 0
            else
              if off < 224 then
                if off < 216 then
                  if off == 208 then 0x3755ce758a171cf5 else 0
                else
                  if off == 216 then 0x65f798f157b0ccb9 else 0
              else
                if off < 232 then
                  if off == 224 then 0xad0105fdb6d6aa52 else 0
                else
                  if off == 232 then 0x1227a1b3037f0979 else 0
      else
        if off < 360 then
          if off < 296 then
            if off < 264 then
              if off < 248 then
                if off == 240 then 0xeb9bf329dca8bfda else 0
              else
                if off < 256 then
                  if off == 248 then 0x0101010101010101 else 0
                else
                  if off == 256 then 0x0101010101010101 else 0
            else
              if off < 280 then
                if off < 272 then
                  if off == 264 then 0x0101010101010101 else 0
                else
                  if off == 272 then 0x0101010101010101 else 0
              else
                if off < 288 then
                  if off == 280 then 0x3df335cf848a5203 else 0
                else
                  if off == 288 then 0x1435d99221b3f1be else 0
          else
            if off < 328 then
              if off < 312 then
                if off < 304 then
                  if off == 296 then 0x79b0d08433629d4e else 0
                else
                  if off == 304 then 0x96819b10007c68ca else 0
              else
                if off < 320 then
                  if off == 312 then 0xee0ac05de8371bcf else 0
                else
                  if off == 320 then 0x1e157fb30801f194 else 0
            else
              if off < 344 then
                if off < 336 then
                  if off == 328 then 0x77ae0c2aaeb3372a else 0
                else
                  if off == 336 then 0xd7c4b98d48831f52 else 0
              else
                if off < 352 then
                  if off == 344 then 0xb311179442f72655 else 0
                else
                  if off == 352 then 0xdaf6f64fa40b53bc else 0
        else
          if off < 416 then
            if off < 384 then
              if off < 368 then
                if off == 360 then 0x412f83af71abf0b0 else 0
              else
                if off < 376 then
                  if off == 368 then 0x609cedda9f3bfea7 else 0
                else
                  if off == 376 then 0x0000000000000008 else 0
            else
              if off < 400 then
                if off < 392 then
                  if off == 384 then 0x0000000000000003 else 0
                else
                  if off == 392 then 0x000000000000000a else 0
              else
                if off < 408 then
                  if off == 400 then 0x3aea8dc60f4b5f53 else 0
                else
                  if off == 408 then 0x2bbacf86b1b89db8 else 0
          else
            if off < 448 then
              if off < 432 then
                if off < 424 then
                  if off == 416 then 0x0c12a18ab348722f else 0
                else
                  if off == 424 then 0xf2806705dff1c80f else 0
              else
                if off < 440 then
                  if off == 432 then 0x0000000000000003 else 0
                else
                  if off == 440 then 0x000000000000000a else 0
            else
              if off < 464 then
                if off < 456 then
                  if off == 448 then 0x3aea8dc60f4b5f53 else 0
                else
                  if off == 456 then 0x2bbacf86b1b89db8 else 0
              else
                if off < 472 then
                  if off == 464 then 0x0c12a18ab348722f else 0
                else
                  if off == 472 then 0xf2806705dff1c80f else 0
    else
      if off < 712 then
        if off < 592 then
          if off < 536 then
            if off < 504 then
              if off < 488 then
                if off == 480 then 0x0000000000000003 else 0
              else
                if off < 496 then
                  if off == 488 then 0x000000000000000a else 0
                else
                  if off == 496 then 0x3aea8dc60f4b5f53 else 0
            else
              if off < 520 then
                if off < 512 then
                  if off == 504 then 0x2bbacf86b1b89db8 else 0
                else
                  if off == 512 then 0x0c12a18ab348722f else 0
              else
                if off < 528 then
                  if off == 520 then 0xf2806705dff1c80f else 0
                else
                  if off == 528 then 0x000000000000001e else 0
          else
            if off < 560 then
              if off < 544 then
                if off == 536 then 0x0000000000000028 else 0
              else
                if off < 552 then
                  if off == 544 then 0xc6bead79229edf70 else 0
                else
                  if off == 552 then 0x22c9841192f22bd1 else 0
            else
              if off < 576 then
                if off < 568 then
                  if off == 560 then 0xf65b0052d84eb22e else 0
                else
                  if off == 568 then 0xaed99ce5529f1340 else 0
              else
                if off < 584 then
                  if off == 576 then 0xac1f03ff5d6a5cf9 else 0
                else
                  if off == 584 then 0xae0c61b6546a1a7b else 0
        else
          if off < 648 then
            if off < 616 then
              if off < 600 then
                if off == 592 then 0xe16ba6e8f7393bb8 else 0
              else
                if off < 608 then
                  if off == 600 then 0x2ded11a5a4faf56f else 0
                else
                  if off == 608 then 0xc5bcabe681da0d3f else 0
            else
              if off < 632 then
                if off < 624 then
                  if off == 616 then 0x777151f89d357cf1 else 0
                else
                  if off == 624 then 0x94ced4f3ff2d9d76 else 0
              else
                if off < 640 then
                  if off == 632 then 0xb20dfb2da8e97c2e else 0
                else
                  if off == 640 then 0x0000000000000002 else 0
          else
            if off < 680 then
              if off < 664 then
                if off < 656 then
                  if off == 648 then 0x0000000000000014 else 0
                else
                  if off == 656 then 0xf392621e16db4c27 else 0
              else
                if off < 672 then
                  if off == 664 then 0x064ba2862234aa16 else 0
                else
                  if off == 672 then 0x4b58540ee73e4662 else 0
            else
              if off < 696 then
                if off < 688 then
                  if off == 680 then 0xa6dc1fbe0a24cdc9 else 0
                else
                  if off == 688 then 0x2679ba838e4542ba else 0
              else
                if off < 704 then
                  if off == 696 then 0xafcab99a3e8f8bba else 0
                else
                  if off == 704 then 0x51c5a8dd18491c0f else 0
      else
        if off < 992 then
          if off < 928 then
            if off < 896 then
              if off < 880 then
                if off == 712 then 0x4bb76510eb7a4f08 else 0
              else
                if off < 888 then
                  if off == 880 then 0x0000000000000003 else 0
                else
                  if off == 888 then 0x000000000000001e else 0
            else
              if off < 912 then
                if off < 904 then
                  if off == 896 then 0x3aea8dc60f4b5f53 else 0
                else
                  if off == 904 then 0x2bbacf86b1b89db8 else 0
              else
                if off < 920 then
                  if off == 912 then 0x0c12a18ab348722f else 0
                else
                  if off == 920 then 0xf2806705dff1c80f else 0
          else
            if off < 960 then
              if off < 944 then
                if off < 936 then
                  if off == 928 then 0x0000000000000003 else 0
                else
                  if off == 936 then 0x000000000000001e else 0
              else
                if off < 952 then
                  if off == 944 then 0x3aea8dc60f4b5f53 else 0
                else
                  if off == 952 then 0x2bbacf86b1b89db8 else 0
            else
              if off < 976 then
                if off < 968 then
                  if off == 960 then 0x0c12a18ab348722f else 0
                else
                  if off == 968 then 0xf2806705dff1c80f else 0
              else
                if off < 984 then
                  if off == 976 then 0x0000000000000003 else 0
                else
                  if off == 984 then 0x000000000000001e else 0
        else
          if off < 1064 then
            if off < 1016 then
              if off < 1000 then
                if off == 992 then 0x3aea8dc60f4b5f53 else 0
              else
                if off < 1008 then
                  if off == 1000 then 0x2bbacf86b1b89db8 else 0
                else
                  if off == 1008 then 0x0c12a18ab348722f else 0
            else
              if off < 1048 then
                if off < 1024 then
                  if off == 1016 then 0xf2806705dff1c80f else 0
                else
                  if off == 1024 then 0x000000000009ec00 else 0
              else
                if off < 1056 then
                  if off == 1048 then 0x4fa8e464d9747a67 else 0
                else
                  if off == 1056 then 0x5c7b53b5a82550fa else 0
          else
            if off < 1096 then
              if off < 1080 then
                if off < 1072 then
                  if off == 1064 then 0x47856e146dad374a else 0
                else
                  if off == 1072 then 0xc407a2844673ac83 else 0
              else
                if off < 1088 then
                  if off == 1080 then 0x41d16951e25f99db else 0
                else
                  if off == 1088 then 0x1fa0ba92babbb9ca else 0
            else
              if off < 1112 then
                if off < 1104 then
                  if off == 1096 then 0x2acbf47dce1e2e9f else 0
                else
                  if off == 1104 then 0x9d1fcc7ff39051c0 else 0
              else
                if off < 1120 then
                  if off == 1112 then 0x241d799bd1f85221 else 0
                else
                  if off == 1120 then 0x6cab2e5fe1423245 else 0
  else
    if off < 11864 then
      if off < 11624 then
        if off < 1264 then
          if off < 1208 then
            if off < 1160 then
              if off < 1136 then
                if off == 1128 then 0x00d35e6a7bfacfb7 else 0
              else
                if off < 1144 then
                  if off == 1136 then 0x12db8198060e9697 else 0
                else
                  if off == 1144 then 0x0000000000000001 else 0
            else
              if off < 1184 then
                if off < 1168 then
                  if off == 1160 then 0x0000000000000009 else 0
                else
                  if off == 1168 then 0x0000000000000001 else 0
              else
                if off < 1192 then
                  if off == 1184 then 0x0000000000000009 else 0
                else
                  if off == 1192 then 0x0000000000000001 else 0
          else
            if off < 1232 then
              if off < 1216 then
                if off == 1208 then 0x0000000000000009 else 0
              else
                if off < 1224 then
                  if off == 1216 then 0x55512ca97faebf51 else 0
                else
                  if off == 1224 then 0x410e7642d43acd12 else 0
            else
              if off < 1248 then
                if off < 1240 then
                  if off == 1232 then 0xf61339ecdf592e61 else 0
                else
                  if off == 1240 then 0x68b05542c021b770 else 0
              else
                if off < 1256 then
                  if off == 1248 then 0x31b976c4e626b9b1 else 0
                else
                  if off == 1256 then 0x32a3e7cc8a3990a5 else 0
        else
          if off < 11560 then
            if off < 11528 then
              if off < 1272 then
                if off == 1264 then 0x4a52789a98b9dfc9 else 0
              else
                if off < 11520 then
                  if off == 1272 then 0x013b3bed93651e94 else 0
                else
                  if off == 11520 then 0xffffffffffffffff else 0
            else
              if off < 11544 then
                if off < 11536 then
                  if off == 11528 then 0x00000000000000ff else 0
                else
                  if off == 11536 then 0x55512ca97faebf51 else 0
              else
                if off < 11552 then
                  if off == 11544 then 0x410e7642d43acd12 else 0
                else
                  if off == 11552 then 0xf61339ecdf592e61 else 0
          else
            if off < 11592 then
              if off < 11576 then
                if off < 11568 then
                  if off == 11560 then 0x68b05542c021b770 else 0
                else
                  if off == 11568 then 0x7991ec669cd14547 else 0
              else
                if off < 11584 then
                  if off == 11576 then 0xf19e4056700925fa else 0
                else
                  if off == 11584 then 0x8ffd4ba7a1b66769 else 0
            else
              if off < 11608 then
                if off < 11600 then
                  if off == 11592 then 0x150663598f52fd7a else 0
                else
                  if off == 11600 then 0x00000000003e0300 else 0
              else
                if off < 11616 then
                  if off == 11608 then 0x00000000000002a0 else 0
                else
                  if off == 11616 then 0x0000000000000008 else 0
      else
        if off < 11744 then
          if off < 11680 then
            if off < 11648 then
              if off < 11632 then
                if off == 11624 then 0x0000000000000001 else 0
              else
                if off < 11640 then
                  if off == 11632 then 0x65f798f157b0ccb9 else 0
                else
                  if off == 11640 then 0xad0105fdb6d6aa52 else 0
            else
              if off < 11664 then
                if off < 11656 then
                  if off == 11648 then 0x1227a1b3037f0979 else 0
                else
                  if off == 11656 then 0xeb9bf329dca8bfda else 0
              else
                if off < 11672 then
                  if off == 11664 then 0x31b976c4e626b9b1 else 0
                else
                  if off == 11672 then 0x32a3e7cc8a3990a5 else 0
          else
            if off < 11712 then
              if off < 11696 then
                if off < 11688 then
                  if off == 11680 then 0x4a52789a98b9dfc9 else 0
                else
                  if off == 11688 then 0x013b3bed93651e94 else 0
              else
                if off < 11704 then
                  if off == 11696 then 0x000000000000000a else 0
                else
                  if off == 11704 then 0x0000000000000028 else 0
            else
              if off < 11728 then
                if off < 11720 then
                  if off == 11712 then 0xffb6f0927729fc22 else 0
                else
                  if off == 11720 then 0x0a0cdb7edbcfbfc0 else 0
              else
                if off < 11736 then
                  if off == 11728 then 0xe3c05e365a024ea1 else 0
                else
                  if off == 11736 then 0xb674cb29386ee842 else 0
        else
          if off < 11800 then
            if off < 11768 then
              if off < 11752 then
                if off == 11744 then 0x81a213bc3b7959d7 else 0
              else
                if off < 11760 then
                  if off == 11752 then 0xa8fbb6ad767c829a else 0
                else
                  if off == 11760 then 0xd0f2497f00ee9aa4 else 0
            else
              if off < 11784 then
                if off < 11776 then
                  if off == 11768 then 0x482cad25b8992d99 else 0
                else
                  if off == 11776 then 0xf98f8a171c695563 else 0
              else
                if off < 11792 then
                  if off == 11784 then 0x5e95fb8a47a70710 else 0
                else
                  if off == 11792 then 0x0357b2e7632c35f7 else 0
          else
            if off < 11832 then
              if off < 11816 then
                if off < 11808 then
                  if off == 11800 then 0x561ae2268bf74c98 else 0
                else
                  if off == 11808 then 0xb8168d6ff6a493ee else 0
              else
                if off < 11824 then
                  if off == 11816 then 0xfccdfc9feb9bbb19 else 0
                else
                  if off == 11824 then 0x326aee7fe81214dc else 0
            else
              if off < 11848 then
                if off < 11840 then
                  if off == 11832 then 0x4871e6e0a1992a4c else 0
                else
                  if off == 11840 then 0xbd32337570898ae2 else 0
              else
                if off < 11856 then
                  if off == 11848 then 0xefb2b0e613f4fe72 else 0
                else
                  if off == 11856 then 0x41c1a27adaad4a1b else 0
    else
      if off < 12104 then
        if off < 11984 then
          if off < 11920 then
            if off < 11888 then
              if off < 11872 then
                if off == 11864 then 0x51b376682a7133f2 else 0
              else
                if off < 11880 then
                  if off == 11872 then 0xa4b8b19f86c1eed4 else 0
                else
                  if off == 11880 then 0x5531a9d56a5117e8 else 0
            else
              if off < 11904 then
                if off < 11896 then
                  if off == 11888 then 0xe816ebc30568b57c else 0
                else
                  if off == 11896 then 0x6978df47d603a8f3 else 0
              else
                if off < 11912 then
                  if off == 11904 then 0x6eb07d2b448a2c77 else 0
                else
                  if off == 11912 then 0xdebcbcccc1fb6c16 else 0
          else
            if off < 11952 then
              if off < 11936 then
                if off < 11928 then
                  if off == 11920 then 0xf38ee9a476ba3e6f else 0
                else
                  if off == 11928 then 0xefd637225019c5ff else 0
              else
                if off < 11944 then
                  if off == 11936 then 0xb238caee7f8a3c35 else 0
                else
                  if off == 11944 then 0xdb6f58d20b6e53c4 else 0
            else
              if off < 11968 then
                if off < 11960 then
                  if off == 11952 then 0x1d9f050ee570d018 else 0
                else
                  if off == 11960 then 0xe17c7ab9efbff843 else 0
              else
                if off < 11976 then
                  if off == 11968 then 0xc907e252bde3a07e else 0
                else
                  if off == 11976 then 0xe604075ca6ebb0d3 else 0
        else
          if off < 12040 then
            if off < 12008 then
              if off < 11992 then
                if off == 11984 then 0x52175a168e2dca6f else 0
              else
                if off < 12000 then
                  if off == 11992 then 0x13e46041fc74b118 else 0
                else
                  if off == 12000 then 0x0000000000000003 else 0
            else
              if off < 12024 then
                if off < 12016 then
                  if off == 12008 then 0x0000000000000001 else 0
                else
                  if off == 12016 then 0x0000000000000003 else 0
              else
                if off < 12032 then
                  if off == 12024 then 0x0000000000000027 else 0
                else
                  if off == 12032 then 0x0000000000000002 else 0
          else
            if off < 12072 then
              if off < 12056 then
                if off < 12048 then
                  if off == 12040 then 0x0000000000000003 else 0
                else
                  if off == 12048 then 0x0000000000000001 else 0
              else
                if off < 12064 then
                  if off == 12056 then 0x0000000000000027 else 0
                else
                  if off == 12064 then 0x0000000000000002 else 0
            else
              if off < 12088 then
                if off < 12080 then
                  if off == 12072 then 0x0000000000000003 else 0
                else
                  if off == 12080 then 0x0000000000000001 else 0
              else
                if off < 12096 then
                  if off == 12088 then 0x0000000000000027 else 0
                else
                  if off == 12096 then 0x0000000000000003 else 0
      else
        if off < 12224 then
          if off < 12160 then
            if off < 12128 then
              if off < 12112 then
                if off == 12104 then 0x0000000000000001 else 0
              else
                if off < 12120 then
                  if off == 12112 then 0x0000000000000003 else 0
                else
                  if off == 12120 then 0x0000000000000027 else 0
            else
              if off < 12144 then
                if off < 12136 then
                  if off == 12128 then 0x0000000000000002 else 0
                else
                  if off == 12136 then 0x0000000000000003 else 0
              else
                if off < 12152 then
                  if off == 12144 then 0x0000000000000001 else 0
                else
                  if off == 12152 then 0x0000000000000027 else 0
          else
            if off < 12192 then
              if off < 12176 then
                if off < 12168 then
                  if off == 12160 then 0x0000000000000002 else 0
                else
                  if off == 12168 then 0x0000000000000003 else 0
              else
                if off < 12184 then
                  if off == 12176 then 0x0000000000000001 else 0
                else
                  if off == 12184 then 0x0000000000000027 else 0
            else
              if off < 12208 then
                if off < 12200 then
                  if off == 12192 then 0x0000000000000003 else 0
                else
                  if off == 12200 then 0x0000000000000001 else 0
              else
                if off < 12216 then
                  if off == 12208 then 0x0000000000000003 else 0
                else
                  if off == 12216 then 0x0000000000000027 else 0
        else
          if off < 12280 then
            if off < 12248 then
              if off < 12232 then
                if off == 12224 then 0x0000000000000002 else 0
              else
                if off < 12240 then
                  if off == 12232 then 0x0000000000000003 else 0
                else
                  if off == 12240 then 0x0000000000000001 else 0
            else
              if off < 12264 then
                if off < 12256 then
                  if off == 12248 then 0x0000000000000027 else 0
                else
                  if off == 12256 then 0x0000000000000002 else 0
              else
                if off < 12272 then
                  if off == 12264 then 0x0000000000000003 else 0
                else
                  if off == 12272 then 0x0000000000000001 else 0
          else
            if off < 22552 then
              if off < 22536 then
                if off < 22528 then
                  if off == 12280 then 0x0000000000000410 else 0
                else
                  if off == 22528 then 0xffffffffffffffff else 0
              else
                if off < 22544 then
                  if off == 22536 then 0x0000000000000008 else 0
                else
                  if off == 22544 then 0x0000000000000003 else 0
            else
              if off < 22568 then
                if off < 22560 then
                  if off == 22552 then 0x7991ec669cd14547 else 0
                else
                  if off == 22560 then 0xf19e4056700925fa else 0
              else
                if off < 22576 then
                  if off == 22568 then 0x8ffd4ba7a1b66769 else 0
                else
                  if off == 22576 then 0x150663598f52fd7a else 0

def observed : SvmState := { SvmState.empty with
  slot := 1040, mem := fun ptr =>
    let x := ptr - input
    (value (x &&& 0xfffffffffffffff8) >>> ((x &&& 7) * 8)).toUInt8 }

theorem funded : Plan.Funded observed 6664960 650240 := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,rfl,rfl,?_,?_,rfl,?_,?_,?_,?_⟩
  · rfl
  · refine ⟨rfl,?_,rfl,?_,?_,?_,rfl⟩
    · exact Eq.trans (b := (⟨0x7991ec669cd14547,0xf19e4056700925fa,0x8ffd4ba7a1b66769,0x150663598f52fd7a⟩ : Pubkey)) rfl rfl
    · exact Eq.trans (b := (⟨0x55512ca97faebf51,0x410e7642d43acd12,0xf61339ecdf592e61,0x68b05542c021b770⟩ : Pubkey)) rfl rfl
    · exact Eq.trans (b := (⟨0x31b976c4e626b9b1,0x32a3e7cc8a3990a5,0x4a52789a98b9dfc9,0x13b3bed93651e94⟩ : Pubkey)) rfl rfl
    · exact Eq.trans (b := (⟨0x65f798f157b0ccb9,0xad0105fdb6d6aa52,0x1227a1b3037f0979,0xeb9bf329dca8bfda⟩ : Pubkey)) rfl rfl
  · refine ⟨?_,?_,?_⟩
    · exact Eq.trans (b := (10:UInt64)) rfl rfl
    · exact Eq.trans (b := (40:UInt64)) rfl rfl
    all_goals decide
  · decide
  · intro i
    unfold AuraIndependentMarket.releasedOffset
    split <;> rfl
  · decide
  · decide

def seats : List Seat :=
  [⟨0x22fc297792f0b6ffc0bfcfdb7edb0c0aa14e025a365ec0e342e86e3829cb74b6,0xd8accdb911350874a0c3369711be4622a18cb3cef62611699d221c03e5c7a0df,0x0837759a8ec5fa62dbdfa0673752ca593d3189199f399bfcfc7cce729f786eec,0x84574cf553f62c99d3cc58c31451ad77aff96aba35260f777eb1bb510ab20849,0⟩,
   ⟨0xd759793bbc13a2819a827c76adb6fba8a49aee007f49f2d0992d99b825ad2c48,0xda3469a4d741fdff6738de09ed2f252fa896c6a3797da8bfee91e79e7aa789ab,0xde0c3aaf3af4dcc46bed9062255e8f80ff3aefb678c4dc1c0a0078d68d86fcd9,0xb1080e1bb44a948bd061be6ad66c1fb5fc4fb80271b4bf216acf3e1e4f82a7fe,0⟩,
   ⟨0x6355691c178a8ff91007a7478afb955ef7352c63e7b25703984cf78b26e21a56,0x9ac6d7403c0036f81cb2b304f13508065cfc8d9183423e7d9f72d5593f3910bd,0xfe9cfd066a7a08f4f0a60e8d5d7be812405920bba7bf7ae0bc5578b15c80c855,0x4b329c8590058edaf1b0d555d2d89e7e6a44b3843da1d977ffbad7f0e8c0dc24,0⟩,
   ⟨0xee93a4f66f8d16b819bb9beb9ffccdfcdc1412e87fee6a324c2a99a1e0e67148,0x7d985377064fa9dd550766ea83784e1dd78708d9821789172cc434fb89249aaa,0xe12e786e754786eb32b1d5d2e2a3ec5bc9614eb91704bb3fe34405a61a5f3253,0x71008e81583ff42347c0418d9513c6584e3e994e1ca643f787fa47aa95f518fa,1⟩,
   ⟨0xe28a8970753332bd72fef413e6b0b2ef1b4aadda7aa2c141f233712a6876b351,0x2ae61682c9fb7aa7145847d9ec832758a7d49664f81c8449234b98dfa3c55396,0xffebaefdb7c8b127e2a258e8229a7b2b3ef3a658753cc94b81c448ab212c3a29,0xa34db60dd1cdcac1aaa1b4aa39a846e5d8840d3e8619374101362abc15269c86,1⟩,
   ⟨0xd4eec1869fb1b8a4e817516ad5a931557cb56805c3eb16e8f3a803d647df7869,0x160d3202462477a53f01c03d26b9f154b150e7ec094b75f5ffc601a6d8a69a16,0x85e292930a404ea6027d2f3bcfbf56d27682658d2f736ee5f23d5da0d562ff49,0x00389cc8c5ee60c2ccb764e3e1388fca4b16bea5e0e47fcc73828e978e38d820,1⟩,
   ⟨0x772c8a442b7db06e166cfbc1ccbcbcde6f3eba76a4e98ef3ffc519502237d6ef,0xfad2408b9e8f05276b8b48e7447bf5d93fdbf928b387437ad0b45354c852974b,0x4bd2a1539ff27747757a4070dabc5b753a0c6eec96c2db72db921b1ae70bcefd,0xb5dcdde3eb633abe694e985465bd13f988d3922c2068024d194979e45ae63fdd,2⟩,
   ⟨0x353c8a7feeca38b2c4536e0bd2586fdb18d070e50e059f1d43f8bfefb97a7ce1,0x43751e3019834b96b4a29362dd641e840a0c212c38e7a9c2042802faf16f59c4,0xbf4fd3e712706579110071fd8e2318158159fcb62c0ff85a9b6db74d7cb12bf9,0xe0d2c9010f09a9606511a03dc58a980a9a3ca3c195b90a74af70f6fdc7defb3c,2⟩,
   ⟨0x7ea0e3bd52e207c9d3b0eba65c0704e66fca2d8e165a175218b174fc4160e413,0xb538108c9d4ef4ca20987ef09051a6e89189c892af9fe41ae4c13dc9192462b1,0xd1ed82433f96e711a5cc6950eb478dac837bed8721c560da9b99923fdbb63c13,0xceb4c3d1380b69418e6677c5211c8c08991cf73b0412867c7542b289ab1f7d91,2⟩]

def reading (seat : Seat) : Report :=
  if seat.wallet = 0x22fc297792f0b6ffc0bfcfdb7edb0c0aa14e025a365ec0e342e86e3829cb74b6 then
    ⟨0xa1e5c54f22fa73457200ca6060ab7029b597a7d1362cea61b4dbd129c404e9c6,0x99b846c520dca464154e8b2d8608053515fa40758131df3f683e9db0acf9b278,3⟩ else
  if seat.wallet = 0xd759793bbc13a2819a827c76adb6fba8a49aee007f49f2d0992d99b825ad2c48 then
    ⟨0x3a4b75574d4685450cfe4cdc1111c4f46eb0c351364761e006d8a3481fced92b,0xf59463fd6ce38add8fb7a3449f9397bbec337118b4822d78a0156496b25710ca,2⟩ else
  if seat.wallet = 0x6355691c178a8ff91007a7478afb955ef7352c63e7b25703984cf78b26e21a56 then
    ⟨0x1f5c459c1b57faa58955677aa699d3b2eb1f36c2f7d767e7df6199e7dd3a71eb,0x91d9dbbcb56cb6f58549cc1300a8d117d589f3d72cd82036cd7d7d967e984c74,2⟩ else
  if seat.wallet = 0xee93a4f66f8d16b819bb9beb9ffccdfcdc1412e87fee6a324c2a99a1e0e67148 then
    ⟨0x80f6602dae4af7c2eaf0539efe8f60f7e3245f50be5e9c7aff49bf16b4147684,0x2273a04f345bd7ee3b4f34479db15c6df80851f32dbe6fb2e3422b76b66844e4,3⟩ else
  if seat.wallet = 0xe28a8970753332bd72fef413e6b0b2ef1b4aadda7aa2c141f233712a6876b351 then
    ⟨0xfd9680dcfb527c009bb7fe135ba15a41e1579c6a6b90585333c895eae61f750b,0xabf1388b5d2054a331af3616528c7c02036a587146a7ebd3b67d45db16b48b87,2⟩ else
  if seat.wallet = 0xd4eec1869fb1b8a4e817516ad5a931557cb56805c3eb16e8f3a803d647df7869 then
    ⟨0x5a6617b432bd145995d0639bfe87fc8a84bd3a5c68ff2402e15866377835736f,0xeb22cf108485017eba7ed24996196f2079a823202bec00808143e9195d14ad8e,2⟩ else
  if seat.wallet = 0x772c8a442b7db06e166cfbc1ccbcbcde6f3eba76a4e98ef3ffc519502237d6ef then
    ⟨0x12384834adf28af7b0142d9ffcac4ad8e92a5ecbb79f2063809ac91988c57bdb,0xa27ebdd0164b34193574372ae18d0d8a130e5db057255cb9afcb66a9e18a59af,3⟩ else
  if seat.wallet = 0x353c8a7feeca38b2c4536e0bd2586fdb18d070e50e059f1d43f8bfefb97a7ce1 then
    ⟨0x77dc6f9585b9c08096c71816e4c2e1a360e4392405f8ba2626a0640f9873ef68,0x539a47c2246c87270bbc2c09af52f2886208dcbcbe34a7242b8ca21b62f992a2,2⟩ else
  if seat.wallet = 0x7ea0e3bd52e207c9d3b0eba65c0704e66fca2d8e165a175218b174fc4160e413 then
    ⟨0x83de54cc00dfa9df24d917c90b6f6b8ca38d3d38fdb8034a843d1c5ababe51e8,0x1283b6e06b6e19a4974f507b5c223cf404c08192cbd40ce29bbf8eb6bd4bdd56,2⟩ else
  ⟨0,0,0⟩

-- These labels are extracted from the captured accounts. The separate
-- public replay verifies the signatures corresponding to those bytes.
theorem distinct : Provenance seats reading := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  all_goals decide

theorem allPosted :
    (posted seats reading).length = 9 ∧
    ((posted seats reading).map fun s => (reading s).sample).Nodup ∧
    ((posted seats reading).map fun s => (reading s).receipt).Nodup ∧
    seats.all (fun s => (reading s).sample != 0 && (reading s).receipt != 0) = true := by
  exact ⟨by decide,distinct.samples,distinct.receipts,by decide⟩

theorem normalized : rows observed wallet = seats.map (fun a => (reading a).value) := by
  decide

theorem late : word observed wallet 664 = 1040 ∧ word observed wallet 88 = 40 ∧
    word observed wallet 640 = 2 := by
  exact ⟨rfl,rfl,rfl⟩

/-- The captured event contains a unique compatible outcome. -/
theorem audit : Model.accepted (rows observed wallet) = true := by
  decide

-- Reconstruct what had arrived by the review slot from the captured
-- immutable publication slots. An empty row's code is already zero.
def atReview : List UInt64 :=
  [384,416,448,480,512,544,576,608,640].map fun off =>
    if word observed wallet (off + 24) ≤ word observed wallet 88 then
      word observed wallet off
    else 0

/-- V10 would approve the first five Yes reports. V11 admits both
    explanations at review, so it must wait for new evidence. -/
theorem beforeLate :
    atReview = [3,2,2,3,2,2,3,2,0] ∧
    resolve atReview = DirectRange.paidYes ∧
    AuraEnforce.Model.accepted atReview = true ∧
    Model.compatible atReview DirectRange.paidYes = true ∧
    Model.compatible atReview DirectRange.paidNo = true ∧
    Model.compatible atReview AuraChallengeMarket.refundedDispute = false ∧
    Model.accepted atReview = false := by
  have snapshot : atReview = [3,2,2,3,2,2,3,2,0] := by decide
  rw [snapshot]
  decide

theorem applicable : Model.compatible (rows observed wallet) (AuraTruthRule.winCode true) = true := by
  decide

theorem afterLate :
    resolve (rows observed wallet) = DirectRange.paidYes ∧
    Model.compatible (rows observed wallet) DirectRange.paidNo = false ∧
    Model.compatible (rows observed wallet) AuraChallengeMarket.refundedDispute = false := by
  decide

theorem falseReports :
    (∀ i : UInt64, i < 3 →
      word observed record (1048 + i * 24) = 1 ∧
      word observed record (1056 + i * 24) = 0 ∧
      word observed record (1064 + i * 24) = 9 ∧
      word observed record (288 + i * 48) = DirectRange.paidNo ∧
      word observed record (784 + i * 48) = DirectRange.paidNo) ∧
    word observed record 544 = DirectRange.paidYes ∧
    rows observed wallet = [3,2,2,3,2,2,3,2,2] ∧
    errors (rows observed wallet) DirectRange.paidYes = 3 ∧
    (rows observed wallet).count 0 = 0 := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  intro i valid
  have lim : i.toNat < 3 := UInt64.lt_iff_toNat_lt.mp valid
  have which : i = 0 ∨ i = 1 ∨ i = 2 := by
    simp only [← UInt64.toNat_inj,UInt64.toNat_zero,UInt64.toNat_one]
    rw [show (2:UInt64).toNat = 2 from rfl]
    omega
  rcases which with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actualCredits (first : UInt64) (order : first < 2) :
    ∃ a c t d u, entrypoint input observed = .ok () a ∧
      a.readU64 (field 0) = DirectRange.paidYes ∧
      entrypoint input c = .ok () t ∧
      (t.readU64 (balance wallet)).toNat = (if first == 0 then 1050240 else 650240) ∧
      entrypoint input d = .ok () u ∧
      (u.readU64 (balance wallet)).toNat = (if first == 0 then 650240 else 1050240) ∧
      (u.readU64 (balance record)).toNat = 6664960 := by
  obtain ⟨a,c,t,d,u,ok,out,exec1,exec2,one,two,_,_,_,sum⟩ :=
    AuraFive.Sequence.bothOrders (winner := true) funded audit applicable order
  have lim : first.toNat < 2 := UInt64.lt_iff_toNat_lt.mp order
  have cases : first = 0 ∨ first = 1 := by
    simp only [← UInt64.toNat_inj,UInt64.toNat_zero,UInt64.toNat_one]
    omega
  refine ⟨a,c,t,d,u,ok,out,exec1,?_,exec2,?_,?_⟩
  · rcases cases with rfl|rfl <;> exact one.amount
  · rcases cases with rfl|rfl <;> exact two.amount
  · rw [one.amount,two.amount] at sum
    rcases cases with rfl | rfl
    · change (u.readU64 (balance record)).toNat + 1050240 + 650240 = 8365440 at sum
      omega
    · change (u.readU64 (balance record)).toNat + 650240 + 1050240 = 8365440 at sum
      omega

end Foundra.AuraFive.Witness
