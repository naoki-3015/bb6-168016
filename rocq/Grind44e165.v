Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 247). *)
Lemma NUM76X166 : 153512508 = 153512510 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
