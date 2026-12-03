Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 920). *)
Lemma NUM78X4165 : 84903962 = S 84903961.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
