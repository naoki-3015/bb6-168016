(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64bk. *)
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
               Grind32e13 Grind32e14 Grind32e17 Grind32e18 Grind32e21 Grind32g29.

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

Lemma CASCADE64bk : forall w,
  hsteps (HB [19450; 5591; 3692; 468; 49; 14; 5] 168026 1 312957 ((434710, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 434709 1 3 (repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 2181: sTUP *)
  apply (hsteps_trans _ (HC [19450; 5591; 3692; 468; 49; 14; 5] 168026 312956 2 ((434708, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X216.
    rewrite NUM64X217.
    apply (sTUP [19450; 5591; 3692; 468; 49; 14; 5] 168026 312957 434710 2 ((1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 2182: hGRIND_even 156476 *)
  apply (hsteps_trans _ (HB [19450; 5591; 3692; 468; 49; 14; 5] 168025 1 312956 ((2, 2) :: (434708, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X218.
    rewrite NUM64X219.
    apply (hGRIND_even 156476 [19450; 5591; 3692; 468; 49; 14; 5] 168025 ((434708, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 2183: P TUP2_1 *)
  apply (hsteps_trans _ (HC [168026; 19450; 5591; 3692; 468; 49; 14; 5] 312956 1 2 ((434706, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X220.
    rewrite NUM64X221.
    rewrite NUM64X222.
    apply (sTUP2_1 [19450; 5591; 3692; 468; 49; 14; 5] 168025 312955 434708 ((1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 2184: P TDN *)
  apply (hsteps_trans _ (HB [168026; 19450; 5591; 3692; 468; 49; 14; 5] 312956 1 4 ((434706, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [168026; 19450; 5591; 3692; 468; 49; 14; 5] 312956 ((434706, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 2185: sTUP *)
  apply (hsteps_trans _ (HC [168026; 19450; 5591; 3692; 468; 49; 14; 5] 312956 3 2 ((434704, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X223.
    apply (sTUP [168026; 19450; 5591; 3692; 468; 49; 14; 5] 312956 4 434706 2 ((1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 2186: CLEANG_even 217351 *)
  apply (hsteps_trans _ (HB [168026; 19450; 5591; 3692; 468; 49; 14; 5] 312956 1 434708 ((2, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X224.
    rewrite NUM64X225.
    apply (CLEANG_even 217351 [168026; 19450; 5591; 3692; 468; 49; 14; 5] 312956 ((1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 2187: P TRANS2_1 *)
  rewrite NUM64X226.
  rewrite NUM64X227.
  rewrite NUM64X228.
  apply (sTRANS2_1 [168026; 19450; 5591; 3692; 468; 49; 14; 5] 312956 434707 1 (repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64bl: steps 2188-2188 of the CASCADE64 chain. *)
