(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75ax. *)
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
               Grind43g25.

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

Lemma CASCADE75ax : forall w,
  hsteps (HB [174164; 29128; 3343; 1031; 648; 77; 35; 20; 0] 256034 1 58770 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 691208 ++ (2036305, 2) :: (1, 1) :: repeat (1, 2) 8289450 ++ (126150662, 2) :: (1, 1) :: repeat (1, 2) 297937662 ++ (87470969, 2) :: (1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [174164; 29128; 3343; 1031; 648; 77; 35; 20; 0] 256035 1 58772 ((1, 1) :: repeat (1, 2) 691208 ++ (2036305, 2) :: (1, 1) :: repeat (1, 2) 8289450 ++ (126150662, 2) :: (1, 1) :: repeat (1, 2) 297937662 ++ (87470969, 2) :: (1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 256035 with (256034 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 58772 with (58770 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1597: M pop12 (1,) *)
  apply (pop12 1 [174164; 29128; 3343; 1031; 648; 77; 35; 20; 0] 256034 58770 ((1, 1) :: repeat (1, 2) 691208 ++ (2036305, 2) :: (1, 1) :: repeat (1, 2) 8289450 ++ (126150662, 2) :: (1, 1) :: repeat (1, 2) 297937662 ++ (87470969, 2) :: (1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75ay: steps 1598-1598 of the CASCADE75 chain. *)
