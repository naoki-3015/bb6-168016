Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 218). *)
Lemma NUM75X1582 : 705403267 = 2 * 352701632 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
