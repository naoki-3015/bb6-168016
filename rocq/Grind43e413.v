Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 470). *)
Lemma NUM75X1178 : 68924000 = 2 * 34461998 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
