Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 859). *)
Lemma NUM78X2675 : 113237226 = 2 * 19137560 + 74962106.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
