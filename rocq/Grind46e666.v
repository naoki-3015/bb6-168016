Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 614). *)
Lemma NUM78X1624 : 445833798 = 2 * 222916895 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
