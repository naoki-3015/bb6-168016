Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 447). *)
Lemma NUM75X2219 : 81177044 = 81177046 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
