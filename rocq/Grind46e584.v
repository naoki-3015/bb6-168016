Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 540). *)
Lemma NUM78X4664 : 725067516 = S 725067515.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
