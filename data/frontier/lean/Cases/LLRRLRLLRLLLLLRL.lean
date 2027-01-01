import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-309,-1544,8,11⟩,0x307effffffffffffffff7f,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.right,.left,.left,.left,.left,.left,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 12954416231
def period : Nat := 340

def a0 : Packed := ⟨(-302,-1541),.west,0xf09000000000009010b0701000000040109060200000c0c0b07030200000a07060402000000090603020000000006050200000000000304010000000000010101000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-304,-1541),.east,0xf0900000000000a020b070201000005050c080501000c0c0f0c060501000a07090804020100090706050201000007060302010000000404010100000000010101000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-304,-1535),.east,0x110b00000000000b05100a030100010608110b0601000d10140e060501000c0c0c08040201000b0a07050201000007080502010000000404020100000000010101000000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-308,-1537),.west,0x110b00000000000b06100a030100010609120c0701000d101411090702000c0c0c0b080402000b0a07080602000007090705040100000407060201010000020404010000000001010101000000000000000000000000⟩
def a256 : Packed := ⟨(-304,-1539),.west,0x110b00000000000b06110b03010001060a140d0702010d1015150c0805010c0c0c0f0c0605010b0c080908040201070b0a07050201000407080502010000020404020100000001010101000000000000000000000000⟩
def a320 : Packed := ⟨(-306,-1541),.east,0x110b00000000000b06110b03010001060b160f0903010d111619110b07010c0d1014110906020b0c0c0c0b070302070b0a07060402000407080502020000020404020100000001010101000000000000000000000000⟩
def a340 : Packed := ⟨(-304,-1543),.west,0x110b00000000000b06110b03010001060b160f0903010d111619110b07010c0d1014110906020b0c0c0c0b070302070b0a07060402000407090603020000020406050200000001020304010000000001010101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a340 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a340 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a340 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLRLLLLLRL.blank_if_entry
