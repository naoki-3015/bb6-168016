Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 589). *)
Lemma NUM78X420 : 558158992 = 558158994 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
