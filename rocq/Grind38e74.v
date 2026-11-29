Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 76). *)
Lemma NUM70X370 : 83962874 = 2 * 41981435 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
