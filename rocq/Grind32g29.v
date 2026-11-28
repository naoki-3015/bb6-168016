(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64bj. *)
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
               Grind32g28.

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

Lemma CASCADE64bj : forall w,
  hsteps (HB [19450; 5591; 3692; 468; 49; 14; 5] 33818 1 44541 (repeat (1, 2) 134208 ++ (434710, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [19450; 5591; 3692; 468; 49; 14; 5] 168026 1 312957 ((434710, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  replace 168026 with (33818 + 134208)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 312957 with (44541 + 2 * 134208)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 2180: M pop12 (134208,) *)
  apply (pop12 134208 [19450; 5591; 3692; 468; 49; 14; 5] 33818 44541 ((434710, 2) :: (1, 1) :: repeat (1, 2) 1864629 ++ (6154311, 2) :: (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64bk: steps 2181-2187 of the CASCADE64 chain. *)
