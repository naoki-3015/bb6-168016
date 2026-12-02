Require Import Arith Lia.
Require Import Grind44h.
Lemma P76s5725 : 21307277 + 1 <= 49603190.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
