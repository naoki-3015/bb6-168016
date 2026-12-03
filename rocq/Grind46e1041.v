Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 952). *)
Lemma NUM78X2743 : 74962104 = 2 * 37481049 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
