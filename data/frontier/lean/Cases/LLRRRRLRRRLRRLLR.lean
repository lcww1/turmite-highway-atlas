import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRLRRRLRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-52,2470,10,8⟩,0xff3feffbff7fc7f0e018,⟨[.left,.left,.right,.right,.right,.right,.left,.right,.right,.right,.left,.right,.right,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 71918731963
def period : Nat := 260

def a0 : Packed := ⟨(-52,2473),.east,0x1010101020201000000010406070404070400000104090d0d0d0d0700000002070d0207010a0000000004090e0000000000000000040b000000⟩
def a64 : Packed := ⟨(-46,2473),.east,0x1010206060201000000010409100c060906000001040b111111120a00000002070d0209040b0000000004090e0000000000000000040b000000⟩
def a128 : Packed := ⟨(-50,2475),.east,0x1010202020201010000010407090a08030200000104090e120c060906000102070d111111120a00000004090d0209040b0000000004090e0000000000000000040b000000⟩
def a192 : Packed := ⟨(-44,2475),.east,0x203030202020101000002070a0c0b080402000001070d11150e070906000104090e141413130a000000040b10040b050b00000000050c100000000000000000050c000000⟩
def a256 : Packed := ⟨(-50,2475),.west,0x1010101020201010000010406070404070401000104090d0d0d0d0602000102070d121711090906000104090e141615130a000000040b10040b050b00000000050c100000000000000000050c000000⟩
def a260 : Packed := ⟨(-50,2475),.east,0x1010101020201010000010406070404070401000104090d0d0d0d0703000102070d1217110a0a06000104090e141615130a000000040b10040b050b00000000050c100000000000000000050c000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a260 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a260 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a260 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRLRRRLRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRRRLRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLRRRLRRLLR.blank_if_entry
