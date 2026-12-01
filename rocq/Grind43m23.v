Require Import Arith Lia.
Require Import Grind43h.
Lemma P75u12476 : 1 <= 3998475681.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
