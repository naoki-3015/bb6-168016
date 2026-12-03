Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 599). *)
Lemma NUM78X4308 : 523282012 = 2 * 169807926 + 183666160.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
