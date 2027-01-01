import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLLLRLLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2530,-1083,10,9⟩,0x3fcffbffffffeff9ff0fc1c,⟨[.left,.left,.left,.right,.left,.left,.left,.left,.right,.left,.left,.left,.left,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 42995421702
def period : Nat := 348

def a0 : Packed := ⟨(2533,-1083),.north,0x20200000000000303030606000000000004080609000000000303050a0909000000030708070f030e0c00000000090a0008070200000000000b0e030000⟩
def a64 : Packed := ⟨(2535,-1077),.north,0x10100000202000000000205030306060000030303080906090000000408060b0e09090000000409090b13030e0c000000000a0c0209070200000000000c10040000⟩
def a128 : Packed := ⟨(2531,-1081),.south,0x202000000000003030306060300000000040806090b0700000303040909090c0000000408060b0f0c0b0000000409090b1405100d000000000a0c0209080300000000000c10040000⟩
def a192 : Packed := ⟨(2537,-1079),.south,0x202000000000003030306060300030300040806090b0700030603060b09090c00000005090911130e0c000000040a0c121907120d000000000c100409080300000000000d11040000⟩
def a256 : Packed := ⟨(2535,-1077),.south,0x30300000202000000000306030306060300030303080906090b07030708060b0e09090c00030709090b13130e0c000003070a0c121907120d000000000c100409080300000000000d11040000⟩
def a320 : Packed := ⟨(2533,-1079),.north,0x202000000000003030306060300000000040806090b0703000303040909090c0b07030708060b0f0d0c0c00030709090b1417120d000003070a0c121908130d000000000c100409080300000000000d11040000⟩
def a348 : Packed := ⟨(2535,-1081),.north,0x202000000000003030306060300000000040806090b0703000303050a09090c0b07030708070f130e0c0c000307090a101817120d000003070b0e131908130d000000000d110409080300000000000d11040000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a348 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a348 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a348 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLLLRLLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLLLRLLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLLLRLLLLRRR.blank_if_entry
