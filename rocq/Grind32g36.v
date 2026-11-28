(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64bq. *)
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
               Grind32e1 Grind32e12 Grind32e2 Grind32e4 Grind32e5 Grind32e56 Grind32e57 Grind32e58 Grind32m2 Grind32m4 Grind32m5 Grind32g35.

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

Lemma CASCADE64bq : forall w,
  hsteps (HB [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 17692506 1 34080801 ((11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [34080801; 17692506; 2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 11447437 1 3 (repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 2198: sTUP *)
  apply (hsteps_trans _ (HC [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 17692506 34080800 2 ((11447436, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X241.
    rewrite NUM64X242.
    apply (sTUP [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 17692506 34080801 11447438 2 ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 2199: hGRIND_even 17040398 *)
  apply (hsteps_trans _ (HB [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 17692505 1 34080800 ((2, 2) :: (11447436, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X243.
    rewrite NUM64X244.
    apply (hGRIND_even 17040398 [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 17692505 ((11447436, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); [exact P64u2199 | exact P64s2199].
  }
  (* step 2200: P TUP2_1 *)
  apply (hsteps_trans _ (HC [17692506; 2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 34080800 1 2 ((11447434, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X245.
    rewrite NUM64X246.
    rewrite NUM64X247.
    apply (sTUP2_1 [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 17692505 34080799 11447436 ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 2201: P TDN *)
  apply (hsteps_trans _ (HB [17692506; 2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 34080800 1 4 ((11447434, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [17692506; 2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 34080800 ((11447434, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 2202: sTUP *)
  apply (hsteps_trans _ (HC [17692506; 2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 34080800 3 2 ((11447432, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X248.
    apply (sTUP [17692506; 2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 34080800 4 11447434 2 ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 2203: CLEANG_even 5723715 *)
  apply (hsteps_trans _ (HB [17692506; 2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 34080800 1 11447436 ((2, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X249.
    rewrite NUM64X250.
    apply (CLEANG_even 5723715 [17692506; 2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 34080800 ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); exact P64s2203.
  }
  (* step 2204: P TRANS2_1 *)
  rewrite NUM64X251.
  rewrite NUM64X252.
  rewrite NUM64X253.
  apply (sTRANS2_1 [17692506; 2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 34080800 11447435 1 (repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64br: steps 2205-2205 of the CASCADE64 chain. *)
