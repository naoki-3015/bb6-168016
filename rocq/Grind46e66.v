Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1057). *)
Lemma NUM78X3690 : 48945610 = 2 * 24472802 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
