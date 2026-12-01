Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 359). *)
Lemma NUM75X2194 : 141464002 = 2 * 70731999 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
