Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 513). *)
Lemma NUM75X2342 : 51104428 = 2 * 25552212 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
