Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 253). *)
Lemma NUM72X1276 : 47324641 = 2 * 23662319 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
