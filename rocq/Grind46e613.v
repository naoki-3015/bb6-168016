Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 567). *)
Lemma NUM78X4669 : 642947096 = 2 * 321473544 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
