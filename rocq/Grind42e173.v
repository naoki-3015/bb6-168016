Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 254). *)
Lemma NUM74X798 : 55579185 = 2 * 6632714 + 42313757.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
