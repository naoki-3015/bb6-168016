(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76fq. *)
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
               Grind44g103.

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

Lemma CASCADE76fq : forall w,
  hsteps (HB [32275; 6584; 819; 243; 150; 20; 0] 44668 1 12809 (repeat (1, 2) 103936 ++ (562755, 2) :: (1, 1) :: repeat (1, 2) 1822362 ++ (1072974, 2) :: (1, 1) :: repeat (1, 2) 11212488 ++ (87464524, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [32275; 6584; 819; 243; 150; 20; 0] 148604 1 220681 ((562755, 2) :: (1, 1) :: repeat (1, 2) 1822362 ++ (1072974, 2) :: (1, 1) :: repeat (1, 2) 11212488 ++ (87464524, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  replace 148604 with (44668 + 103936)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 220681 with (12809 + 2 * 103936)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 4882: M pop12 (103936,) *)
  apply (pop12 103936 [32275; 6584; 819; 243; 150; 20; 0] 44668 12809 ((562755, 2) :: (1, 1) :: repeat (1, 2) 1822362 ++ (1072974, 2) :: (1, 1) :: repeat (1, 2) 11212488 ++ (87464524, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); closearith.
Qed.

(* CASCADE76fr: steps 4883-4938 of the CASCADE76 chain. *)
