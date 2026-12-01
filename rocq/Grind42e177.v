Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 258). *)
Lemma NUM74X459 : 50971806 = 50971808 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
