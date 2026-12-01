Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s2874 : 43735480 + 2 <= 595875326.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
