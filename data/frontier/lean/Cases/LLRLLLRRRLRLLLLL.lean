import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨72,2066,8,16⟩,0x3f7fffffffff3f1f1f1f1f1f1f1e1e18,⟨[.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 16105198896
def period : Nat := 212

def a0 : Packed := ⟨(76,2066),.north,0x202000000000102050502000000050607060200000009090904000000000000060103020000000000050703000000000009060300000000000502020000000000040000000000000003010000000000000301000000000000040200000000000004020000000000000402000000⟩
def a64 : Packed := ⟨(78,2078),.north,0x101020200000000030405050200000007090807030000000a0a0a0501030200000006010405020000000006080300000000000a070300000000000603020000000000050302000000000005050200000000000504010000000000050401000000000005030000000000000503000000⟩
def a128 : Packed := ⟨(76,2078),.south,0x101000000000001030504030200000307090807030000070a0a0a050103020a0a0b06010405020000070206070200000000070a0400000000000a070300000000000603020000000000050302000000000005050200000000000504010000000000050401000000000005030000000000000503000000⟩
def a192 : Packed := ⟨(74,2070),.south,0x2020000000101020505020001030506070602000307090909040000070a0a0b060103020a0a0b07020507030000070207090603000000070b0502020000000a080400000000000603030100000000050303010000000005050200000000000504010000000000050401000000000005030000000000000503000000⟩
def a212 : Packed := ⟨(74,2068),.north,0x2020000000101020505020001030506070602000307090909040000070a0a0b060103020a0a0b07020507030000070207090603000000070b0502020000000a080400000000000603030100000000050303010000000005050402000000000505040200000000050504020000000005030202000000000503000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRRRLRLLLLL.blank_if_entry
