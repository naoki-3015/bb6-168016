(* ================================================================= *)
(* Phase 72 (tail): the TOP26 front (TOP72_TO_TOP26). *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind39a Grind39ab Grind39h
               Grind40a Grind40h Grind40j.
(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

(* ----------------------------------------------------------------- *)
(* TOP72_TO_TOP26: the TOP25 state at (2j, 2) reaches TOP26 at     *)
(* the pair (2 * (j - 448515424901), 2).  The front is the Phase 71   *)
(* front verbatim at the new constants: the first TUP rewrites     *)
(* via NUM71h (448515424898 = 448515424899 - 1, inherited from           *)
(* Grind39a.v), the hGRIND_even 224257712447 step rewrites the goal   *)
(* by NUM71a / NUM71b, and the TUP2_1 step rewrites via NUM71i' /  *)
(* NUM71b.  The two closed <= premises of the front steps are      *)
(* discharged by the leb lemmas S71h0 / S71g1 / S71g2 / S72a1,     *)
(* never by lia on the 448515M atoms.                                 *)
(* ----------------------------------------------------------------- *)

Lemma TOP72_TO_TOP26 : forall j beta, 448515424902 <= j -> 2 <= beta ->
  hsteps (HB [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 321765375861 1 448515424899
            ((2 * j, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 658375001412 1 904006860901
            ((2 * (j - 448515424901), 2) :: (1, 1)
             :: repeat (1, 2) (beta - 1)) 1).
Proof.
  intros j beta Hj Hb.
  assert (Hj4 : 4 <= j).
  { apply Nat.le_trans with 448515424902; [closearith | exact Hj]. }
  assert (Hr : 1 <= j - 448515424901).
  { assert (E : 448515424901 = 448515424902 - 1)
      by (exact S72f1).
    rewrite E. lia. }
  assert (Heq : 2 * j - 6 = 2 * 448515424898 + 2 * (j - 448515424901)).
  { assert (E1 : 448515424901 = S (S (S 448515424898)))
      by (exact S72f2).
    assert (E2 : 448515424902 = S (S (S (S 448515424898))))
      by (exact S72f3).
    rewrite E1. rewrite E2 in Hj. lia. }
  apply (hsteps_trans _ (HC [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 321765375861
    448515424898 2 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM71h.
    apply (sTUP [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 321765375861 448515424899 (2 * j) 2
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S71h0 | lia]. }
  apply (hsteps_trans _ (HB [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5]
    321765375860 1 448515424898 ((2, 2) :: (2 * j - 2, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM71a. rewrite NUM71b.
    apply (hGRIND_even 224257712447 [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5]
           321765375860 ((2 * j - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1); [exact S71g1 | exact S71g2]. }
  apply (hsteps_trans _ (HC [321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 448515424898 1 2 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM71i'. rewrite NUM71b.
    assert (E : ((2 * j - 2 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP2_1 [52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 321765375860
           448515424897 (2 * j - 2) ((1, 1) :: repeat (1, 2) (beta - 1))
           1); lia. }
  apply (hsteps_trans _ (HB [321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 448515424898 1 4 ((2 * j - 4, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { apply (sTDN [321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 448515424898
           ((2 * j - 4, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
           1). }
  apply (hsteps_trans _ (HC [321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 448515424898 3 2 ((2 * j - 6, 2) :: (1, 1)
            :: repeat (1, 2) (beta - 1)) 1)).
  { assert (E : ((2 * j - 4 - 2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1))
              = ((2 * j - 6, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)))
      by sec_eq.
    rewrite <- E.
    apply (sTUP [321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 448515424898
           4 (2 * j - 4) 2 ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      lia. }
  apply (hsteps_trans _ (HC [321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5]
    0 3 2 (repeat (1, 2) 448515424898
     ++ ((2 * (j - 448515424901), 2) :: (1, 1)
         :: repeat (1, 2) (beta - 1))) 1)).
  { rewrite Heq.
    apply (DIPGRIND 448515424898 (2 * (j - 448515424901))
           [321765375861; 52464894125; 26923062600; 2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5]
           ((1, 1) :: repeat (1, 2) (beta - 1)) 1);
      [exact S72a1 | lia]. }
  apply (CASCADE72 ((2 * (j - 448515424901), 2) :: (1, 1)
                    :: repeat (1, 2) (beta - 1))).
Qed.

Print Assumptions TOP72_TO_TOP26.
