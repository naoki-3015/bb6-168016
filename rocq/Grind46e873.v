Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 800). *)
Lemma NUM78X4304 : 169807926 = S 169807925.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
