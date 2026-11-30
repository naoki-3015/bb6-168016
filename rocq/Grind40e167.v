Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 249). *)
Lemma NUM72X1277 : 47324646 = 2 * 23662319 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
