Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 489). *)
Lemma NUM75X2234 : 60219410 = 2 * 22793948 + 14631514.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
