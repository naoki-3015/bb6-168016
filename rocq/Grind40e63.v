Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 155). *)
Lemma NUM72X711 : 319398611 = 319398613 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
