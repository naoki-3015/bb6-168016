Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 767). *)
Lemma NUM78X766 : 202961619 = 202961618 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
