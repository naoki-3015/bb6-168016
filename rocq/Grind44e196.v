Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 275). *)
Lemma NUM76X546 : 124672742 = 124672744 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
