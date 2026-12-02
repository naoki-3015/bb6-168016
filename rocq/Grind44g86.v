(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76ee. *)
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
               Grind44g85.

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

Lemma CASCADE76ee : forall w,
  hsteps (HB [10794; 1845; 954; 407; 257; 35; 20; 0] 15862 1 11185 (repeat (1, 2) 162851 ++ (947444, 2) :: (1, 1) :: repeat (1, 2) 2463872 ++ (119745000, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [10794; 1845; 954; 407; 257; 35; 20; 0] 178713 1 336887 ((947444, 2) :: (1, 1) :: repeat (1, 2) 2463872 ++ (119745000, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  replace 178713 with (15862 + 162851)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 336887 with (11185 + 2 * 162851)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3506: M pop12 (162851,) *)
  apply (pop12 162851 [10794; 1845; 954; 407; 257; 35; 20; 0] 15862 11185 ((947444, 2) :: (1, 1) :: repeat (1, 2) 2463872 ++ (119745000, 2) :: (1, 1) :: repeat (1, 2) 256674758 ++ (144130121, 2) :: (1, 1) :: repeat (1, 2) 1685617849 ++ (18655681942, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); closearith.
Qed.

(* CASCADE76ef: steps 3507-3562 of the CASCADE76 chain. *)
