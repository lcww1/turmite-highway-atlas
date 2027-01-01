import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRRLLLRLRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2661,1197,14,9⟩,0x3ff0fff3ffcffe3ffcfff3efb3ff8f8c,⟨[.left,.right,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.left,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 54182031450
def period : Nat := 264

def a0 : Packed := ⟨(2661,1199),.north,0x1020202020101010000000000010305040405030304000000000001030506080b0907060400000000000103070c0c0a09060500000000000103000b0b0a0c0a000b04000000010205070a0f0e0c0d0a00000000000003050000000e0f0000⟩
def a64 : Packed := ⟨(2669,1201),.north,0x1020202020101010000000000010305040405030304000000000001030506080b0909080400000000000103080e0e0c0c080500000000000103000f110e0f0b000c050000000103070a0e11100f0f0b000000000001050600000010110000⟩
def a128 : Packed := ⟨(2669,1203),.north,0x1010000000000000000000000000204030202020101010000000000020608060505030304000000000103070a0a0a0b09090804000000010205070a0f0e0c0c080500000000000305000f110e0f0b000c050000010405070a0e11100f0f0b000000010202050600000010110000⟩
def a192 : Packed := ⟨(2673,1203),.south,0x1010000010101010000000000000203010103030303020201000000000305050707060403030100000000020709080807040304000000000103070a0a0a0b09090804000000010205070a0f0e0c0c080500000000000305000f110e0f0b000c050000010405070a0e11100f0f0b000000010202050600000010110000⟩
def a256 : Packed := ⟨(2665,1201),.north,0x1020202020101010000000000010305040405030304030201000001030506080b0907060403010000000103070c0c0a09060404000000000103070b0b0a0c0a0a0904000000010205070a0f0e0c0d090500000000000305000f110e0f0b000c050000010405070a0e11100f0f0b000000010202050600000010110000⟩
def a264 : Packed := ⟨(2663,1201),.north,0x1020202020101010000000000010305040405030304030201000001030506080b0907060403010000000103070c0c0a09060505000000000103070b0b0a0c0a0c0b04000000010205070a0f0e0c0d0a0600000000000305000f110e0f0b000c050000010405070a0e11100f0f0b000000010202050600000010110000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a264 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a264 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a264 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRRLLLRLRLRLL
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLLLRLRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLLLRLRLRLL.blank_if_entry
