Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 950). *)
Lemma NUM78X2745 : 74962105 = S (S 74962103).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
