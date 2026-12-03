Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1053). *)
Lemma NUM78X2532 : 51002301 = 51002303 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
