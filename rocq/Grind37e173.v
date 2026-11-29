Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 88). *)
Lemma NUM69X449 : 295110070 = 2 * 100894932 + 93320206.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
