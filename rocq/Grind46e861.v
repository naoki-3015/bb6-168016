Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 790). *)
Lemma NUM78X4086 : 178158947 = 2 * 60678046 + 56802855.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
