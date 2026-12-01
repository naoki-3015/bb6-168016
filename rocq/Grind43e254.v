Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 327). *)
Lemma NUM75X1408 : 171492350 = 2 * 16948627 + 137595096.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
