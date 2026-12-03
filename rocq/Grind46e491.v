Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 457). *)
Lemma NUM78X765 : 1084211912 = S 1084211911.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
