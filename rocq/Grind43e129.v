Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 214). *)
Lemma NUM75X1583 : 705403272 = 2 * 352701632 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
