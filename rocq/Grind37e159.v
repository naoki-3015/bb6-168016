Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 75). *)
Lemma NUM69X436 : 379530108 = 2 * 42210016 + 295110076.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
