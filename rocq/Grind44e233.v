Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 308). *)
Lemma NUM76X328 : 84803871 = S 84803870.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
