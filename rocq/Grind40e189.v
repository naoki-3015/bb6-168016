Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 269). *)
Lemma NUM72X453 : 41062588 = 2 * 19209156 + 2644276.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
