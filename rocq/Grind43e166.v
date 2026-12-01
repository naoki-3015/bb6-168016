Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 248). *)
Lemma NUM75X2004 : 422180660 = 2 * 211090328 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
