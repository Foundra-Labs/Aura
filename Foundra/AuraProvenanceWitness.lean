import Foundra.AuraProvenancePayment

/-! The fixed market in the 3–1 case. Reconstruct the ABI from the
    pre-finalization capture and check that the theorem applies. -/
set_option warningAsError true
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraProvenance.Witness
open AuraObserveMarket hiding entrypoint
open AuraProvenanceIndependence
open Delivery (input record wallet balance field)
open Sequence (Ready)

private def value (off : UInt64) : UInt64 :=
  if off < 1096 then
    if off < 464 then
      if off < 232 then
        if off < 112 then
          if off < 56 then
            if off < 24 then
              if off < 8 then
                if off == 0 then 0x0000000000000002 else 0
              else
                if off < 16 then
                  if off == 8 then 0x00000000000100ff else 0
                else
                  if off == 16 then 0x57e540c7cd546b97 else 0
            else
              if off < 40 then
                if off < 32 then
                  if off == 24 then 0x9bb49265e9052459 else 0
                else
                  if off == 32 then 0xb328f57d8e2321db else 0
              else
                if off < 48 then
                  if off == 40 then 0x692d0845539fa8c5 else 0
                else
                  if off == 48 then 0xf220412bfb79cb17 else 0
          else
            if off < 80 then
              if off < 64 then
                if off == 56 then 0x086e8d19e465ecb1 else 0
              else
                if off < 72 then
                  if off == 64 then 0xa4e401eb3f818eb2 else 0
                else
                  if off == 72 then 0xce8080e1859b8300 else 0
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
                  if off == 152 then 0x5f3aaef73bf12ceb else 0
              else
                if off < 168 then
                  if off == 160 then 0x2d2709fba1684161 else 0
                else
                  if off == 168 then 0x273752b8c41e7739 else 0
          else
            if off < 200 then
              if off < 184 then
                if off == 176 then 0x63e18eaf6c465e81 else 0
              else
                if off < 192 then
                  if off == 184 then 0x1a77a5a35e45d2a6 else 0
                else
                  if off == 192 then 0x4c11247903cb9fba else 0
            else
              if off < 216 then
                if off < 208 then
                  if off == 200 then 0x426b9f0425f3f992 else 0
                else
                  if off == 208 then 0x69b88b04d939e769 else 0
              else
                if off < 224 then
                  if off == 216 then 0xbeb1d8de77e8a1bc else 0
                else
                  if off == 224 then 0x62fe7693715b543d else 0
      else
        if off < 344 then
          if off < 288 then
            if off < 256 then
              if off < 240 then
                if off == 232 then 0x7791790894fe805a else 0
              else
                if off < 248 then
                  if off == 240 then 0xcbb953085eed046a else 0
                else
                  if off == 248 then 0x0707070707070707 else 0
            else
              if off < 272 then
                if off < 264 then
                  if off == 256 then 0x0707070707070707 else 0
                else
                  if off == 264 then 0x0707070707070707 else 0
              else
                if off < 280 then
                  if off == 272 then 0x0707070707070707 else 0
                else
                  if off == 280 then 0x3df335cf848a5203 else 0
          else
            if off < 312 then
              if off < 296 then
                if off == 288 then 0x1435d99221b3f1be else 0
              else
                if off < 304 then
                  if off == 296 then 0x79b0d08433629d4e else 0
                else
                  if off == 304 then 0x96819b10007c68ca else 0
            else
              if off < 328 then
                if off < 320 then
                  if off == 312 then 0xee0ac05de8371bcf else 0
                else
                  if off == 320 then 0x1e157fb30801f194 else 0
              else
                if off < 336 then
                  if off == 328 then 0x77ae0c2aaeb3372a else 0
                else
                  if off == 336 then 0xd7c4b98d48831f52 else 0
        else
          if off < 400 then
            if off < 368 then
              if off < 352 then
                if off == 344 then 0xb311179442f72655 else 0
              else
                if off < 360 then
                  if off == 352 then 0xdaf6f64fa40b53bc else 0
                else
                  if off == 360 then 0x412f83af71abf0b0 else 0
            else
              if off < 384 then
                if off < 376 then
                  if off == 368 then 0x609cedda9f3bfea7 else 0
                else
                  if off == 376 then 0x0000000000000008 else 0
              else
                if off < 392 then
                  if off == 384 then 0x0000000000000003 else 0
                else
                  if off == 392 then 0x000000000000000a else 0
          else
            if off < 432 then
              if off < 416 then
                if off < 408 then
                  if off == 400 then 0xce7b35ade2779fec else 0
                else
                  if off == 408 then 0x6edc717d77730e49 else 0
              else
                if off < 424 then
                  if off == 416 then 0x3f9fce44d259779a else 0
                else
                  if off == 424 then 0x48ec63a311ec5263 else 0
            else
              if off < 448 then
                if off < 440 then
                  if off == 432 then 0x0000000000000003 else 0
                else
                  if off == 440 then 0x000000000000000a else 0
              else
                if off < 456 then
                  if off == 448 then 0xce7b35ade2779fec else 0
                else
                  if off == 456 then 0x6edc717d77730e49 else 0
    else
      if off < 688 then
        if off < 576 then
          if off < 520 then
            if off < 488 then
              if off < 472 then
                if off == 464 then 0x3f9fce44d259779a else 0
              else
                if off < 480 then
                  if off == 472 then 0x48ec63a311ec5263 else 0
                else
                  if off == 480 then 0x0000000000000003 else 0
            else
              if off < 504 then
                if off < 496 then
                  if off == 488 then 0x000000000000000a else 0
                else
                  if off == 496 then 0xce7b35ade2779fec else 0
              else
                if off < 512 then
                  if off == 504 then 0x6edc717d77730e49 else 0
                else
                  if off == 512 then 0x3f9fce44d259779a else 0
          else
            if off < 544 then
              if off < 528 then
                if off == 520 then 0x48ec63a311ec5263 else 0
              else
                if off < 536 then
                  if off == 528 then 0x000000000000001e else 0
                else
                  if off == 536 then 0x0000000000000028 else 0
            else
              if off < 560 then
                if off < 552 then
                  if off == 544 then 0xc6bead79229edf70 else 0
                else
                  if off == 552 then 0x22c9841192f22bd1 else 0
              else
                if off < 568 then
                  if off == 560 then 0xf65b0052d84eb22e else 0
                else
                  if off == 568 then 0xaed99ce5529f1340 else 0
        else
          if off < 632 then
            if off < 600 then
              if off < 584 then
                if off == 576 then 0xac1f03ff5d6a5cf9 else 0
              else
                if off < 592 then
                  if off == 584 then 0xae0c61b6546a1a7b else 0
                else
                  if off == 592 then 0xe16ba6e8f7393bb8 else 0
            else
              if off < 616 then
                if off < 608 then
                  if off == 600 then 0x2ded11a5a4faf56f else 0
                else
                  if off == 608 then 0xc5bcabe681da0d3f else 0
              else
                if off < 624 then
                  if off == 616 then 0x777151f89d357cf1 else 0
                else
                  if off == 624 then 0x94ced4f3ff2d9d76 else 0
          else
            if off < 656 then
              if off < 640 then
                if off == 632 then 0xb20dfb2da8e97c2e else 0
              else
                if off < 648 then
                  if off == 640 then 0x0000000000000002 else 0
                else
                  if off == 648 then 0x0000000000000014 else 0
            else
              if off < 672 then
                if off < 664 then
                  if off == 656 then 0x67d38378619ca460 else 0
                else
                  if off == 664 then 0x6f05ae9974d7852c else 0
              else
                if off < 680 then
                  if off == 672 then 0x8be8611529d18322 else 0
                else
                  if off == 680 then 0x359c4939775eeafe else 0
      else
        if off < 960 then
          if off < 904 then
            if off < 712 then
              if off < 696 then
                if off == 688 then 0x5f3aaef73bf12ceb else 0
              else
                if off < 704 then
                  if off == 696 then 0x2d2709fba1684161 else 0
                else
                  if off == 704 then 0x273752b8c41e7739 else 0
            else
              if off < 888 then
                if off < 880 then
                  if off == 712 then 0x63e18eaf6c465e81 else 0
                else
                  if off == 880 then 0x0000000000000003 else 0
              else
                if off < 896 then
                  if off == 888 then 0x000000000000001e else 0
                else
                  if off == 896 then 0xce7b35ade2779fec else 0
          else
            if off < 928 then
              if off < 912 then
                if off == 904 then 0x6edc717d77730e49 else 0
              else
                if off < 920 then
                  if off == 912 then 0x3f9fce44d259779a else 0
                else
                  if off == 920 then 0x48ec63a311ec5263 else 0
            else
              if off < 944 then
                if off < 936 then
                  if off == 928 then 0x0000000000000003 else 0
                else
                  if off == 936 then 0x000000000000001e else 0
              else
                if off < 952 then
                  if off == 944 then 0xce7b35ade2779fec else 0
                else
                  if off == 952 then 0x6edc717d77730e49 else 0
        else
          if off < 1016 then
            if off < 984 then
              if off < 968 then
                if off == 960 then 0x3f9fce44d259779a else 0
              else
                if off < 976 then
                  if off == 968 then 0x48ec63a311ec5263 else 0
                else
                  if off == 976 then 0x0000000000000003 else 0
            else
              if off < 1000 then
                if off < 992 then
                  if off == 984 then 0x000000000000001e else 0
                else
                  if off == 992 then 0xce7b35ade2779fec else 0
              else
                if off < 1008 then
                  if off == 1000 then 0x6edc717d77730e49 else 0
                else
                  if off == 1008 then 0x3f9fce44d259779a else 0
          else
            if off < 1064 then
              if off < 1048 then
                if off < 1024 then
                  if off == 1016 then 0x48ec63a311ec5263 else 0
                else
                  if off == 1024 then 0x000000000009ec00 else 0
              else
                if off < 1056 then
                  if off == 1048 then 0x4fa8e464d9747a67 else 0
                else
                  if off == 1056 then 0x5c7b53b5a82550fa else 0
            else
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
    if off < 11816 then
      if off < 11584 then
        if off < 1232 then
          if off < 1160 then
            if off < 1120 then
              if off < 1104 then
                if off == 1096 then 0x2acbf47dce1e2e9f else 0
              else
                if off < 1112 then
                  if off == 1104 then 0x9d1fcc7ff39051c0 else 0
                else
                  if off == 1112 then 0x241d799bd1f85221 else 0
            else
              if off < 1136 then
                if off < 1128 then
                  if off == 1120 then 0x6cab2e5fe1423245 else 0
                else
                  if off == 1128 then 0x00d35e6a7bfacfb7 else 0
              else
                if off < 1144 then
                  if off == 1136 then 0x12db8198060e9697 else 0
                else
                  if off == 1144 then 0x0000000000000001 else 0
          else
            if off < 1192 then
              if off < 1168 then
                if off == 1160 then 0x0000000000000009 else 0
              else
                if off < 1184 then
                  if off == 1168 then 0x0000000000000001 else 0
                else
                  if off == 1184 then 0x0000000000000009 else 0
            else
              if off < 1216 then
                if off < 1208 then
                  if off == 1192 then 0x0000000000000001 else 0
                else
                  if off == 1208 then 0x0000000000000009 else 0
              else
                if off < 1224 then
                  if off == 1216 then 0xf81d72ba331bd876 else 0
                else
                  if off == 1224 then 0xeb346cf20e0b8e9b else 0
        else
          if off < 11528 then
            if off < 1256 then
              if off < 1240 then
                if off == 1232 then 0x8c7944109578e972 else 0
              else
                if off < 1248 then
                  if off == 1240 then 0xd6e6f2dbf6a408d6 else 0
                else
                  if off == 1248 then 0x35780a18ce4c02a4 else 0
            else
              if off < 1272 then
                if off < 1264 then
                  if off == 1256 then 0xee01653286dbd093 else 0
                else
                  if off == 1264 then 0xf8b132afa3c17100 else 0
              else
                if off < 11520 then
                  if off == 1272 then 0xfffcfb437b6ae6f9 else 0
                else
                  if off == 11520 then 0xffffffffffffffff else 0
          else
            if off < 11552 then
              if off < 11536 then
                if off == 11528 then 0x00000000000000ff else 0
              else
                if off < 11544 then
                  if off == 11536 then 0xf81d72ba331bd876 else 0
                else
                  if off == 11544 then 0xeb346cf20e0b8e9b else 0
            else
              if off < 11568 then
                if off < 11560 then
                  if off == 11552 then 0x8c7944109578e972 else 0
                else
                  if off == 11560 then 0xd6e6f2dbf6a408d6 else 0
              else
                if off < 11576 then
                  if off == 11568 then 0xf220412bfb79cb17 else 0
                else
                  if off == 11576 then 0x086e8d19e465ecb1 else 0
      else
        if off < 11696 then
          if off < 11640 then
            if off < 11608 then
              if off < 11592 then
                if off == 11584 then 0xa4e401eb3f818eb2 else 0
              else
                if off < 11600 then
                  if off == 11592 then 0xce8080e1859b8300 else 0
                else
                  if off == 11600 then 0x00000000003e0300 else 0
            else
              if off < 11624 then
                if off < 11616 then
                  if off == 11608 then 0x00000000000002a0 else 0
                else
                  if off == 11616 then 0x0000000000000008 else 0
              else
                if off < 11632 then
                  if off == 11624 then 0x0000000000000001 else 0
                else
                  if off == 11632 then 0xbeb1d8de77e8a1bc else 0
          else
            if off < 11664 then
              if off < 11648 then
                if off == 11640 then 0x62fe7693715b543d else 0
              else
                if off < 11656 then
                  if off == 11648 then 0x7791790894fe805a else 0
                else
                  if off == 11656 then 0xcbb953085eed046a else 0
            else
              if off < 11680 then
                if off < 11672 then
                  if off == 11664 then 0x35780a18ce4c02a4 else 0
                else
                  if off == 11672 then 0xee01653286dbd093 else 0
              else
                if off < 11688 then
                  if off == 11680 then 0xf8b132afa3c17100 else 0
                else
                  if off == 11688 then 0xfffcfb437b6ae6f9 else 0
        else
          if off < 11752 then
            if off < 11720 then
              if off < 11704 then
                if off == 11696 then 0x000000000000000a else 0
              else
                if off < 11712 then
                  if off == 11704 then 0x0000000000000028 else 0
                else
                  if off == 11712 then 0xffb6f0927729fc22 else 0
            else
              if off < 11736 then
                if off < 11728 then
                  if off == 11720 then 0x0a0cdb7edbcfbfc0 else 0
                else
                  if off == 11728 then 0xe3c05e365a024ea1 else 0
              else
                if off < 11744 then
                  if off == 11736 then 0xb674cb29386ee842 else 0
                else
                  if off == 11744 then 0x81a213bc3b7959d7 else 0
          else
            if off < 11784 then
              if off < 11768 then
                if off < 11760 then
                  if off == 11752 then 0xa8fbb6ad767c829a else 0
                else
                  if off == 11760 then 0xd0f2497f00ee9aa4 else 0
              else
                if off < 11776 then
                  if off == 11768 then 0x482cad25b8992d99 else 0
                else
                  if off == 11776 then 0xf98f8a171c695563 else 0
            else
              if off < 11800 then
                if off < 11792 then
                  if off == 11784 then 0x5e95fb8a47a70710 else 0
                else
                  if off == 11792 then 0x0357b2e7632c35f7 else 0
              else
                if off < 11808 then
                  if off == 11800 then 0x561ae2268bf74c98 else 0
                else
                  if off == 11808 then 0xb8168d6ff6a493ee else 0
    else
      if off < 12048 then
        if off < 11928 then
          if off < 11872 then
            if off < 11840 then
              if off < 11824 then
                if off == 11816 then 0xfccdfc9feb9bbb19 else 0
              else
                if off < 11832 then
                  if off == 11824 then 0x326aee7fe81214dc else 0
                else
                  if off == 11832 then 0x4871e6e0a1992a4c else 0
            else
              if off < 11856 then
                if off < 11848 then
                  if off == 11840 then 0xbd32337570898ae2 else 0
                else
                  if off == 11848 then 0xefb2b0e613f4fe72 else 0
              else
                if off < 11864 then
                  if off == 11856 then 0x41c1a27adaad4a1b else 0
                else
                  if off == 11864 then 0x51b376682a7133f2 else 0
          else
            if off < 11896 then
              if off < 11880 then
                if off == 11872 then 0xa4b8b19f86c1eed4 else 0
              else
                if off < 11888 then
                  if off == 11880 then 0x5531a9d56a5117e8 else 0
                else
                  if off == 11888 then 0xe816ebc30568b57c else 0
            else
              if off < 11912 then
                if off < 11904 then
                  if off == 11896 then 0x6978df47d603a8f3 else 0
                else
                  if off == 11904 then 0x6eb07d2b448a2c77 else 0
              else
                if off < 11920 then
                  if off == 11912 then 0xdebcbcccc1fb6c16 else 0
                else
                  if off == 11920 then 0xf38ee9a476ba3e6f else 0
        else
          if off < 11984 then
            if off < 11952 then
              if off < 11936 then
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
            if off < 12016 then
              if off < 12000 then
                if off < 11992 then
                  if off == 11984 then 0x52175a168e2dca6f else 0
                else
                  if off == 11992 then 0x13e46041fc74b118 else 0
              else
                if off < 12008 then
                  if off == 12000 then 0x0000000000000003 else 0
                else
                  if off == 12008 then 0x0000000000000001 else 0
            else
              if off < 12032 then
                if off < 12024 then
                  if off == 12016 then 0x0000000000000003 else 0
                else
                  if off == 12024 then 0x0000000000000027 else 0
              else
                if off < 12040 then
                  if off == 12032 then 0x0000000000000003 else 0
                else
                  if off == 12040 then 0x0000000000000001 else 0
      else
        if off < 12160 then
          if off < 12104 then
            if off < 12072 then
              if off < 12056 then
                if off == 12048 then 0x0000000000000003 else 0
              else
                if off < 12064 then
                  if off == 12056 then 0x0000000000000027 else 0
                else
                  if off == 12064 then 0x0000000000000003 else 0
            else
              if off < 12088 then
                if off < 12080 then
                  if off == 12072 then 0x0000000000000001 else 0
                else
                  if off == 12080 then 0x0000000000000003 else 0
              else
                if off < 12096 then
                  if off == 12088 then 0x0000000000000027 else 0
                else
                  if off == 12096 then 0x0000000000000002 else 0
          else
            if off < 12128 then
              if off < 12112 then
                if off == 12104 then 0x0000000000000003 else 0
              else
                if off < 12120 then
                  if off == 12112 then 0x0000000000000001 else 0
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
          if off < 12216 then
            if off < 12184 then
              if off < 12168 then
                if off == 12160 then 0x0000000000000002 else 0
              else
                if off < 12176 then
                  if off == 12168 then 0x0000000000000003 else 0
                else
                  if off == 12176 then 0x0000000000000001 else 0
            else
              if off < 12200 then
                if off < 12192 then
                  if off == 12184 then 0x0000000000000027 else 0
                else
                  if off == 12192 then 0x0000000000000002 else 0
              else
                if off < 12208 then
                  if off == 12200 then 0x0000000000000003 else 0
                else
                  if off == 12208 then 0x0000000000000001 else 0
          else
            if off < 22552 then
              if off < 22536 then
                if off < 22528 then
                  if off == 12216 then 0x0000000000000410 else 0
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
                  if off == 22552 then 0xf220412bfb79cb17 else 0
                else
                  if off == 22560 then 0x086e8d19e465ecb1 else 0
              else
                if off < 22576 then
                  if off == 22568 then 0xa4e401eb3f818eb2 else 0
                else
                  if off == 22576 then 0xce8080e1859b8300 else 0

def observed : SvmState := { SvmState.empty with
  slot := 1040, mem := fun ptr =>
    let x := ptr - input
    (value (x &&& 0xfffffffffffffff8) >>> ((x &&& 7) * 8)).toUInt8 }

theorem funded : Plan.Funded observed 6664960 650240 := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,rfl,rfl,?_,?_,rfl,?_,?_,?_,?_⟩
  · rfl
  · refine ⟨rfl,?_,rfl,?_,?_,?_,rfl⟩
    · exact Eq.trans (b := (⟨0xf220412bfb79cb17,0x86e8d19e465ecb1,0xa4e401eb3f818eb2,0xce8080e1859b8300⟩ : Pubkey)) rfl rfl
    · exact Eq.trans (b := (⟨0xf81d72ba331bd876,0xeb346cf20e0b8e9b,0x8c7944109578e972,0xd6e6f2dbf6a408d6⟩ : Pubkey)) rfl rfl
    · exact Eq.trans (b := (⟨0x35780a18ce4c02a4,0xee01653286dbd093,0xf8b132afa3c17100,0xfffcfb437b6ae6f9⟩ : Pubkey)) rfl rfl
    · exact Eq.trans (b := (⟨0xbeb1d8de77e8a1bc,0x62fe7693715b543d,0x7791790894fe805a,0xcbb953085eed046a⟩ : Pubkey)) rfl rfl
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
  [⟨0x22fc297792f0b6ffc0bfcfdb7edb0c0aa14e025a365ec0e342e86e3829cb74b6,0xcc8ab5cd77a8cad61a76043d92ad83c4abd623d7881365dc3ff5f54ee29810fa,0x319fc2771896b638bd86cbf3aff475f95502a285949668dc7edd2b719c5aa705,0x8bd5cc010522997fd799a59a30a1f98521c14748500e8cff2af85acb19523c64,0⟩,
   ⟨0xd759793bbc13a2819a827c76adb6fba8a49aee007f49f2d0992d99b825ad2c48,0x0ede9c722585cfbef5881f3006144db2472029fce4d5d3f90cf064f450b57dd5,0x559a8bb7bbcce8be787cd59afd7b4dfb8f57d58bcf7b45fa32712162302f18be,0x2324f8d78eea79cf27c95449a79e6f764a7d392a369f291a52882d51d78622a0,0⟩,
   ⟨0x6355691c178a8ff91007a7478afb955ef7352c63e7b25703984cf78b26e21a56,0xc58bfd9c2f9282d977b31a6bde77934cc1834e98c32eda6e3238d307ac78e08f,0xb5fa278bdd6755667764c4600629958b0759f7d5adc8939af73401101ee2743f,0xf5c000ef6dfe5d7ad1eace1527ca5c90ce36664cc4c30bdb6929f5c0ec19ca52,0⟩,
   ⟨0xee93a4f66f8d16b819bb9beb9ffccdfcdc1412e87fee6a324c2a99a1e0e67148,0x43bbef491a689679c072abd52cbc0fc114ddb9f4b278f08ba99809c8caed27c6,0x32e8a1d6bc84ad6bd23f674bc172cdada848f39e95668dfd25a040dd40a5a14a,0x5073855312e0400b34b3f72cbd7775a1906de1c32c926496f103be1186a9261c,1⟩,
   ⟨0xe28a8970753332bd72fef413e6b0b2ef1b4aadda7aa2c141f233712a6876b351,0x97f7a7823b277ba8dddc4fb2e8a057c4087de79e6d10fa301656158b07a3e43e,0x439fdd37edd22d03f5df04b0e884b6e7b53a9228a5093978223739f1c348c138,0x36e51c7cc0e325f4921cf75f7c662ff7d5dea467f65e602f361d3a3c7c7cce06,1⟩,
   ⟨0xd4eec1869fb1b8a4e817516ad5a931557cb56805c3eb16e8f3a803d647df7869,0x88e74f62324750e2245c845adeb763e488f5271333e4f545e3d51a8656295500,0xa8d1e82c211b5500fbb29a289e576f08fd14db0441d7ebd8896b5bb6e430187e,0x7c9e1819e6a6ef7dc98199decab3ae24db1f001819d1a5aace7555979d8c026d,1⟩,
   ⟨0x772c8a442b7db06e166cfbc1ccbcbcde6f3eba76a4e98ef3ffc519502237d6ef,0x10d3d007c3d77cec3983286a74fef980c656735ab3e83ea61d18198cefe2a0be,0x574c1ed30dab1cd8948b3788e5dd70cad4e9f0378a503dc9caddc7afb23a860d,0xc7d556bbc76cb1a71227c8fa96d7b4df78f321013a37da1c9156cd4656ce0429,2⟩,
   ⟨0x353c8a7feeca38b2c4536e0bd2586fdb18d070e50e059f1d43f8bfefb97a7ce1,0x2d9bd10d361c844a8ab2a136c73d75869b82a1bb26c4ff634cdb320c27d55ee3,0xbdec33649dac14057e8aa5725c0f5b40b52ebe702663d422dbda5e5518f24e5c,0xbda8bf78d3638773f8ef790fb93ca39ea689039145b58cd501f5618c4c1e2e93,2⟩,
   ⟨0x7ea0e3bd52e207c9d3b0eba65c0704e66fca2d8e165a175218b174fc4160e413,0x01068effa38cf9782c8c2d02752e85d7ec19729b01c0e7a92dd678bdb90e7a2b,0x58357a5b511f03654b6b63e9383c3b2bee2a18e042595f9f8a645354685266f1,0x64ead26bd745215bcba842758cbb71aea3364d044c98ce7400be945eb39cb2cf,2⟩]

def reading (seat : Seat) : Report :=
  if seat.wallet = 0x22fc297792f0b6ffc0bfcfdb7edb0c0aa14e025a365ec0e342e86e3829cb74b6 then
    ⟨0xa1e5c54f22fa73457200ca6060ab7029b597a7d1362cea61b4dbd129c404e9c6,0xd6f0011ff5c850400cbbefc32a6a816fb3e5bbe2a33c1bcc82707d8f8d6b31a1,3⟩ else
  if seat.wallet = 0xd759793bbc13a2819a827c76adb6fba8a49aee007f49f2d0992d99b825ad2c48 then
    ⟨0xe694acb1edc88af248ebe6ea61a297a690fa7a00ea1f4b6693a4719349c1ac3e,0xc37744b3dc65b5c489e6233793ff2126442d0ba4a3513df6e3e2a61362ae7266,3⟩ else
  if seat.wallet = 0x6355691c178a8ff91007a7478afb955ef7352c63e7b25703984cf78b26e21a56 then
    ⟨0x63c36cf44a5d0604eb03366ee81cd66d91201f7f2e22731a53393e82af3402a5,0xf7f2f5af19874be4582f9d10976fbe7e6041eacae62a380bd8143356980dcce7,3⟩ else
  if seat.wallet = 0xee93a4f66f8d16b819bb9beb9ffccdfcdc1412e87fee6a324c2a99a1e0e67148 then
    ⟨0x7b9b4666c5c66e9def50f0c702feced03a3c838d12edd7d5fba9422e1f6b1423,0xdac9ba643a163ebe588109db67104a9b3d335da30cdad3eb9fa2887d53be929e,2⟩ else
  if seat.wallet = 0xe28a8970753332bd72fef413e6b0b2ef1b4aadda7aa2c141f233712a6876b351 then
    ⟨0xfd9680dcfb527c009bb7fe135ba15a41e1579c6a6b90585333c895eae61f750b,0xe6cdbb7d73c433884907b291e8f5a597ee3c9552c3f97ef0032a11085709f46a,2⟩ else
  if seat.wallet = 0xd4eec1869fb1b8a4e817516ad5a931557cb56805c3eb16e8f3a803d647df7869 then
    ⟨0x5a6617b432bd145995d0639bfe87fc8a84bd3a5c68ff2402e15866377835736f,0xfc76db328a71d4d46252a8821de3ff42315cd9511d6cf675e61f5605e019e059,2⟩ else
  if seat.wallet = 0x772c8a442b7db06e166cfbc1ccbcbcde6f3eba76a4e98ef3ffc519502237d6ef then
    ⟨0xb5bbb7fd3946473b48ed8bd537c9ded5680f07a8cc77af6101b7c1d6cb8d79ec,0x8910c60c26c6e9399c85b3d2ac0817feaf195243474094cf4d5b443726c4878e,2⟩ else
  if seat.wallet = 0x353c8a7feeca38b2c4536e0bd2586fdb18d070e50e059f1d43f8bfefb97a7ce1 then
    ⟨0x0000000000000000000000000000000000000000000000000000000000000000,0x0000000000000000000000000000000000000000000000000000000000000000,0⟩ else
  if seat.wallet = 0x7ea0e3bd52e207c9d3b0eba65c0704e66fca2d8e165a175218b174fc4160e413 then
    ⟨0x0000000000000000000000000000000000000000000000000000000000000000,0x0000000000000000000000000000000000000000000000000000000000000000,0⟩ else
  ⟨0,0,0⟩

-- These labels are extracted from the captured accounts. The separate
-- public replay verifies the signatures corresponding to those bytes.
theorem distinct : Provenance seats reading := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  all_goals decide

theorem normalized : rows observed wallet = seats.map (fun a => (reading a).value) := by
  decide

theorem late : word observed wallet 600 = 1040 ∧ word observed wallet 88 = 40 ∧
    word observed wallet 576 = 2 := by
  exact ⟨rfl,rfl,rfl⟩

theorem applicable : Ready observed true 6664960 650240 := by
  have f := funded
  exact ⟨f.wire,f.stack,f.owned,f.live,f.version,⟨f.identity,f.window,f.frozen,by decide⟩,
    f.time,by unfold Guarantee.Faithful; decide,f.fresh,f.funded,f.reserveFloor⟩

theorem falseReports :
    (∀ i : UInt64, i < 3 →
      word observed record (1048 + i * 24) = 1 ∧
      word observed record (1056 + i * 24) = 0 ∧
      word observed record (1064 + i * 24) = 9 ∧
      word observed record (288 + i * 48) = DirectRange.paidNo ∧
      word observed record (784 + i * 48) = DirectRange.paidNo) ∧
    word observed record 544 = DirectRange.paidYes ∧
    rows observed wallet = [3,3,3,2,2,2,2,0,0] ∧
    errors (rows observed wallet) DirectRange.paidYes = 3 ∧
    (rows observed wallet).count 0 = 2 := by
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
  obtain ⟨a,c,t,d,u,ok,out,exec1,exec2,one,two,_,sum⟩ := Payment.bothOrders applicable order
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

end Foundra.AuraProvenance.Witness
