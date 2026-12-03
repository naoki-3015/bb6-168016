Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 694). *)
Lemma NUM78X2296 : 278759605 = S 278759604.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
