Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 139). *)
Lemma NUM69X423 : 74020239 = 74020238 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
