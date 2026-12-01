Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 429). *)
Lemma NUM75X253 : 88920238 = 2 * 37230418 + 14459402.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
